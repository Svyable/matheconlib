/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith

/-!
# Exact state aggregation for discounted stochastic control

A finite state map is a lossless controlled aggregation when feasible menus,
rewards and pushed-forward transition rows agree with the coarse model.
These conditions commute with every action score and therefore with
Bellman maximization, including ties and the discounted fixed point.

Equal action scores for every coarse continuation recover the reward and,
at positive discount, the projected transition law. Bellman maximization
alone is not the converse: it can hide a strictly dominated action.

For a surjective state map, a representative in each fiber constructs an
actual coarse model when these same data are constant within each fiber.
This is the classical strong lumpability/bisimulation condition for a
finite controlled Markov chain, not a new MDP interface.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains* (1960), Chapter VI.
* R. Givan, T. Dean and M. Greig (2003), Equivalence notions and model
  minimization in Markov decision processes, Artificial Intelligence 147.
* Conceptual input: Svyable/hopf, docs/research-011.md, section C
  (a visible-bit projection of a four-state stochastic model).
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S C A : Type*} [Fintype S] [Fintype C] [DecidableEq C]

/-- Exact actionwise agreement between a fine model and its coarse model.
Only feasible actions are relevant. -/
structure IsStateAggregation (M : Model S A) (Q : Model C A) (q : S → C) : Prop where
  /-- Menus agree at the image state. -/
  menu_eq : ∀ s, M.menu s = Q.menu (q s)
  /-- Rewards agree for feasible actions. -/
  reward_eq : ∀ s a, a ∈ M.menu s → M.reward s a = Q.reward (q s) a
  /-- The law of the next coarse state agrees for feasible actions. -/
  row_eq : ∀ s a, a ∈ M.menu s → (M.row s a).map q = Q.row (q s) a

/-- The data needed to construct an aggregate model are constant on fibers. -/
structure FiberCompatible (M : Model S A) (q : S → C) : Prop where
  /-- Feasible menus depend only on the coarse state. -/
  menu_eq : ∀ s t, q s = q t → M.menu s = M.menu t
  /-- Feasible rewards depend only on the coarse state. -/
  reward_eq : ∀ s t, q s = q t → ∀ a ∈ M.menu s, M.reward s a = M.reward t a
  /-- Transition mass into each coarse block depends only on the coarse state. -/
  row_eq : ∀ s t, q s = q t → ∀ a ∈ M.menu s, (M.row s a).map q = (M.row t a).map q

variable (M : Model S A) (q : S → C)

/-- Construct the coarse model using one representative per coarse state.
Fiber compatibility is the condition ensuring this choice is lossless. -/
def aggregateModel (rep : C → S) : Model C A where
  menu c := M.menu (rep c)
  available c := M.available (rep c)
  reward c a := M.reward (rep c) a
  row c a := (M.row (rep c) a).map q

theorem aggregateModel_isStateAggregation (rep : C → S) (hrep : Function.RightInverse rep q)
    (h : FiberCompatible M q) : IsStateAggregation M (aggregateModel M q rep) q where
  menu_eq s := h.menu_eq s (rep (q s)) (hrep (q s)).symm
  reward_eq s a ha := h.reward_eq s (rep (q s)) (hrep (q s)).symm a ha
  row_eq s a ha := h.row_eq s (rep (q s)) (hrep (q s)).symm a ha

/-- Any exact coarse model forces the original data to be constant on fibers. -/
theorem IsStateAggregation.fiberCompatible {M : Model S A} {Q : Model C A} {q : S → C}
    (h : IsStateAggregation M Q q) : FiberCompatible M q where
  menu_eq s t hst := by rw [h.menu_eq s, h.menu_eq t, hst]
  reward_eq s t hst a ha := by
    have ht : a ∈ M.menu t := by rw [h.menu_eq t, ← hst, ← h.menu_eq s]; exact ha
    rw [h.reward_eq s a ha, h.reward_eq t a ht, hst]
  row_eq s t hst a ha := by
    have ht : a ∈ M.menu t := by rw [h.menu_eq t, ← hst, ← h.menu_eq s]; exact ha
    rw [h.row_eq s a ha, h.row_eq t a ht, hst]

/-- Thus exact state aggregation exists if and only if the fibers agree,
provided the projection is onto. -/
theorem exists_isStateAggregation_iff (hq : Function.Surjective q) :
    (∃ Q : Model C A, IsStateAggregation M Q q) ↔ FiberCompatible M q := by
  constructor
  · rintro ⟨Q, h⟩
    exact h.fiberCompatible
  · intro h
    let rep : C → S := fun c => Classical.choose (hq c)
    have hrep : Function.RightInverse rep q := fun c => Classical.choose_spec (hq c)
    exact ⟨aggregateModel M q rep, aggregateModel_isStateAggregation M q rep hrep h⟩

variable {M q} {Q : Model C A} (β : ℝ≥0)

theorem IsStateAggregation.score_comp (h : IsStateAggregation M Q q) (v : C → ℝ)
    (s : S) (a : A) (ha : a ∈ M.menu s) :
    score M β (v ∘ q) s a = score Q β v (q s) a := by
  rw [score, score, ← FinDist.expect_map (M.row s a) q v, h.reward_eq s a ha,
    h.row_eq s a ha]

private theorem expect_indicator (d : FinDist C) (c : C) :
    d.expect (fun x => if x = c then (1 : ℝ) else 0) = d.pmf c := by
  simp [FinDist.expect_eq_sum, smul_eq_mul, mul_ite]

/-- All coarse continuation scores identify both the reward and the projected
row at positive discount. No conclusion about a row follows at discount zero. -/
theorem score_comp_iff (hβ : 0 < β) (s : S) (a : A) :
    (∀ v : C → ℝ, score M β (v ∘ q) s a = score Q β v (q s) a) ↔
      M.reward s a = Q.reward (q s) a ∧ (M.row s a).map q = Q.row (q s) a := by
  constructor
  · intro h
    have hr : M.reward s a = Q.reward (q s) a := by
      simpa [score, Function.comp_def, FinDist.expect_const] using h (fun _ => 0)
    refine ⟨hr, FinDist.ext _ _ fun c => ?_⟩
    have he := h (fun x => if x = c then 1 else 0)
    rw [score, score, ← FinDist.expect_map (M.row s a) q, hr, expect_indicator,
      expect_indicator] at he
    exact (mul_left_cancel₀ (ne_of_gt (show (0 : ℝ) < (β : ℝ) from hβ)))
      (add_left_cancel he)
  · rintro ⟨hr, hp⟩ v
    rw [score, score, ← FinDist.expect_map (M.row s a) q v, hr, hp]

/-- Equality of all feasible scores and menus implies equality of the
optimal Bellman update on coarse continuation tables. -/
theorem IsStateAggregation.bellman_comp (h : IsStateAggregation M Q q) (v : C → ℝ) :
    bellman M β (v ∘ q) = bellman Q β v ∘ q := by
  funext s
  change bellman M β (v ∘ q) s = bellman Q β v (q s)
  obtain ⟨a, ha, he⟩ := attained M β (v ∘ q) s
  obtain ⟨b, hb, hf⟩ := attained Q β v (q s)
  have ha' : a ∈ Q.menu (q s) := h.menu_eq s ▸ ha
  have hb' : b ∈ M.menu s := (h.menu_eq s).symm ▸ hb
  have h₁ := score_le_bellman Q β v (q s) ha'
  have h₂ := score_le_bellman M β (v ∘ q) s hb'
  rw [← h.score_comp β v s a ha, ← he] at h₁
  rw [h.score_comp β v s b hb', ← hf] at h₂
  exact le_antisymm h₁ h₂

/-- The discounted optimal value of the fine model is the pullback of the
coarse optimal value, without any mixing assumption. -/
theorem IsStateAggregation.valueFunction_comp (h : IsStateAggregation M Q q) (hβ : β < 1) :
    valueFunction M β hβ = valueFunction Q β hβ ∘ q := by
  symm
  apply (contracts M β hβ).fixedPoint_unique
  change bellman M β (valueFunction Q β hβ ∘ q) = valueFunction Q β hβ ∘ q
  rw [h.bellman_comp β, fixed]

/-- A feasible action is optimal in the fine state iff it is optimal in
the corresponding coarse state, including ties. -/
theorem IsStateAggregation.optimalScore_iff (h : IsStateAggregation M Q q)
    (hβ : β < 1) (s : S) (a : A) (ha : a ∈ M.menu s) :
    score M β (valueFunction M β hβ) s a = valueFunction M β hβ s ↔
      score Q β (valueFunction Q β hβ) (q s) a = valueFunction Q β hβ (q s) := by
  simp only [h.valueFunction_comp β hβ, h.score_comp β _ s a ha, Function.comp_apply]

end MathEconLib.DynamicProgramming.StochasticBellman
