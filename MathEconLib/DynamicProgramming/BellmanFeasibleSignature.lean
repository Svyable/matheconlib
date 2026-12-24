/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanResidualControl

/-!
# Observable decision equivalence

The full reward-table signature retains infeasible entries. For economic decisions the
appropriate quotient ignores those entries. With menus and transition probabilities fixed,
three statements are equivalent: equality of the feasible canonical reward signature,
a potential shift on feasible actions, and equality of all feasible stationary policy
regret tables. In the last direction a single policy selecting a given feasible action
recovers that action's gap from the regret fixed point. This is a scoped classical
reward-shaping characterization, not a claim that welfare levels are invariant.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- Altering rewards only outside the menu cannot change the Bellman operator. -/
theorem bellman_replaceReward_eq_of_feasible (r : S → A → ℝ)
    (h : ∀ s a, a ∈ D.feasible s → r s a = D.reward s a)
    (β : ℝ≥0) (v : S → ℝ) :
    (D.replaceReward r).bellman β v = D.bellman β v := by
  funext s
  have he a (ha : a ∈ D.feasible s) :
      (D.replaceReward r).objective β v s a = D.objective β v s a := by
    change r s a + (β : ℝ) * D.expectedContinuation v s a =
      D.reward s a + (β : ℝ) * D.expectedContinuation v s a
    rw [h s a ha]
  obtain ⟨a, ha, hqa⟩ := (D.replaceReward r).exists_bellman_eq β v s
  obtain ⟨b, hb, hdb⟩ := D.exists_bellman_eq β v s
  apply le_antisymm
  · rw [hqa, he a ha]
    exact D.objective_le_bellman β v s ha
  · rw [hdb, ← he b hb]
    exact (D.replaceReward r).objective_le_bellman β v s hb

theorem optimalValue_replaceReward_eq_of_feasible (r : S → A → ℝ)
    (h : ∀ s a, a ∈ D.feasible s → r s a = D.reward s a)
    (β : ℝ≥0) (hβ : β < 1) :
    (D.replaceReward r).optimalValue β hβ = D.optimalValue β hβ := by
  apply D.eq_optimalValue β hβ
  rw [← D.bellman_replaceReward_eq_of_feasible r h β]
  exact (D.replaceReward r).bellman_optimalValue β hβ

theorem policyValue_replaceReward_eq_of_feasible (r : S → A → ℝ)
    (h : ∀ s a, a ∈ D.feasible s → r s a = D.reward s a)
    (π : S → A) (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) :
    (D.replaceReward r).policyValue π β hβ = D.policyValue π β hβ := by
  apply D.eq_policyValue π β hβ
  funext s
  have he := congrFun ((D.replaceReward r).policyOperator_policyValue π β hβ) s
  change r s (π s) + (β : ℝ) * D.expectedContinuation
    ((D.replaceReward r).policyValue π β hβ) s (π s) = _ at he
  rw [h s (π s) (hπ s)] at he
  exact he

/-- Equality of the canonical action field on feasible pairs is the exact potential
equivalence on that same domain. No constraint on the declared infeasible rewards. -/
theorem feasibleSignature_eq_iff (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    (∀ s a, a ∈ D.feasible s →
      (D.replaceReward r).canonicalResidualReward β hβ s a =
        D.canonicalResidualReward β hβ s a) ↔
      ∃ v : S → ℝ, ∀ s a, a ∈ D.feasible s → r s a = (D.recenter β v).reward s a := by
  constructor
  · intro h
    let V := D.optimalValue β hβ
    let W := (D.replaceReward r).optimalValue β hβ
    refine ⟨fun s ↦ V s - W s, ?_⟩
    intro s a ha
    have he := h s a ha
    change r s a + (β : ℝ) * D.expectedContinuation W s a - W s =
      D.reward s a + (β : ℝ) * D.expectedContinuation V s a - V s at he
    change r s a = D.reward s a +
      (β : ℝ) * D.expectedContinuation (fun t ↦ V t - W t) s a - (V s - W s)
    have hx : D.expectedContinuation (fun t ↦ V t - W t) s a =
        D.expectedContinuation V s a - D.expectedContinuation W s a := by
      unfold expectedContinuation
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
    rw [hx]
    linarith only [he]
  · rintro ⟨v, hv⟩ s a ha
    let Q := D.recenter β v
    have hval : (D.replaceReward r).optimalValue β hβ = Q.optimalValue β hβ :=
      Q.optimalValue_replaceReward_eq_of_feasible r hv β hβ
    have he : (D.replaceReward r).canonicalResidualReward β hβ s a =
        Q.canonicalResidualReward β hβ s a := by
      change r s a + (β : ℝ) * D.expectedContinuation
          ((D.replaceReward r).optimalValue β hβ) s a -
          (D.replaceReward r).optimalValue β hβ s =
        Q.reward s a + (β : ℝ) * D.expectedContinuation (Q.optimalValue β hβ) s a -
          Q.optimalValue β hβ s
      rw [hval, hv s a ha]
    exact he.trans (congrFun (congrFun (D.canonicalResidualReward_recenter β hβ v) s) a)

/-- Knowing the regret of each feasible policy, at each starting state, is equivalent to
knowing every feasible action gap. It does not determine absolute welfare levels. -/
theorem feasibleSignature_eq_iff_policyRegret (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    (∀ s a, a ∈ D.feasible s →
      (D.replaceReward r).canonicalResidualReward β hβ s a =
        D.canonicalResidualReward β hβ s a) ↔
    (∀ π : S → A, D.IsFeasiblePolicy π →
      ∀ s, (D.replaceReward r).optimalValue β hβ s -
        (D.replaceReward r).policyValue π β hβ s =
          D.optimalValue β hβ s - D.policyValue π β hβ s) := by
  let R := D.replaceReward r
  let L := R.recenter β (R.optimalValue β hβ)
  let K := D.recenter β (D.optimalValue β hβ)
  constructor
  · intro h π hπ s
    have hv : L.policyValue π β hβ = K.policyValue π β hβ :=
      K.policyValue_replaceReward_eq_of_feasible L.reward h π hπ β hβ
    change (R.recenter β (R.optimalValue β hβ)).policyValue π β hβ =
      (D.recenter β (D.optimalValue β hβ)).policyValue π β hβ at hv
    rw [R.recenter_policyValue, D.recenter_policyValue] at hv
    have hs := congrFun hv s
    change R.optimalValue β hβ s - R.policyValue π β hβ s =
      D.optimalValue β hβ s - D.policyValue π β hβ s
    linarith only [hs]
  · intro h s a ha
    classical
    let π : S → A := fun t ↦ if t = s then a else D.greedyPolicy β (D.optimalValue β hβ) t
    have hπ : D.IsFeasiblePolicy π := by
      intro t
      by_cases ht : t = s
      · subst t
        simpa [π] using ha
      · simpa [π, ht] using D.greedyPolicy_feasible β (D.optimalValue β hβ) t
    have hp : π s = a := by simp [π]
    have hv : L.policyValue π β hβ = K.policyValue π β hβ := by
      change (R.recenter β (R.optimalValue β hβ)).policyValue π β hβ =
        (D.recenter β (D.optimalValue β hβ)).policyValue π β hβ
      rw [R.recenter_policyValue, D.recenter_policyValue]
      funext t
      have ht := h π hπ t
      change R.optimalValue β hβ t - R.policyValue π β hβ t =
        D.optimalValue β hβ t - D.policyValue π β hβ t at ht
      linarith only [ht]
    have hL := congrFun (L.policyOperator_policyValue π β hβ) s
    have hK := congrFun (K.policyOperator_policyValue π β hβ) s
    change R.canonicalResidualReward β hβ s (π s) +
      (β : ℝ) * D.expectedContinuation (L.policyValue π β hβ) s (π s) =
        L.policyValue π β hβ s at hL
    change D.canonicalResidualReward β hβ s (π s) +
      (β : ℝ) * D.expectedContinuation (K.policyValue π β hβ) s (π s) =
        K.policyValue π β hβ s at hK
    rw [hv, hp] at hL
    rw [hp] at hK
    change R.canonicalResidualReward β hβ s a = D.canonicalResidualReward β hβ s a
    linarith only [hL, hK]

/-- The exact economic quotient: all feasible stationary deviations have identical regret
if and only if the rewards differ by a potential on feasible pairs. -/
theorem policyRegret_eq_iff_feasiblePotential (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    (∀ π : S → A, D.IsFeasiblePolicy π →
      ∀ s, (D.replaceReward r).optimalValue β hβ s -
        (D.replaceReward r).policyValue π β hβ s =
          D.optimalValue β hβ s - D.policyValue π β hβ s) ↔
      ∃ v : S → ℝ, ∀ s a, a ∈ D.feasible s → r s a = (D.recenter β v).reward s a :=
  (D.feasibleSignature_eq_iff_policyRegret β hβ r).symm.trans
    (D.feasibleSignature_eq_iff β hβ r)

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
