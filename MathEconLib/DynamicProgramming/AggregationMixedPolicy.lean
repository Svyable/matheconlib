/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StateAggregation
public import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Law-dependent mixed-policy transport for exact state aggregation

Exact controlled aggregation preserves each feasible action's reward and
projected transition row. A policy that observes the fine state can nevertheless
choose different actions in the same coarse block. There need not be a single
coarse-policy kernel that replicates its next-state law for every initial law.

For a specified current law, average the fine action laws conditionally on each
coarse state. The resulting coarse mixed policy exactly reproduces the next
coarse marginal and expected Bellman action score. Zero-mass blocks contribute
nothing under the native conditional fallback. The policy is feasible at all
positive-mass blocks; at null blocks the chosen fallback may be replaced by any
feasible action law without changing the result.

Iterating this construction yields exact finite-time marginals with a
law-dependent sequence of coarse policies. It does not assert observational
equivalence of all history-dependent tests under a single stationary coarse
policy. This is a randomized-policy consumer of the Kemeny–Snell controlled
aggregation interface, not a second quotient definition.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal BigOperators

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S C A : Type*} [Fintype S] [Fintype C] [Fintype A] [DecidableEq C]

/-- One coarse action law: the fine policy averaged within the specified
current state law's conditional fiber. -/
def conditionalAction (μ : FinDist S) (q : S → C) (π : S → FinDist A)
    (c : C) : FinDist A :=
  FinDist.finMixture (μ.conditionalOnOrSelf {s | q s = c}) π

private theorem map_mass_eq_fiber (μ : FinDist S) (q : S → C) (c : C) :
    (μ.map q).pmf c = μ.probEvent {s | q s = c} := by
  rw [FinDist.pmf_eq_coe, FinDist.map_apply, FinDist.probEvent_eq_sum_filter]
  rfl

/-- The induced coarse state-action law matches every real test of the
original coarse state and action. Null coarse states have zero weight. -/
theorem conditionalAction_expect (μ : FinDist S) (q : S → C) (π : S → FinDist A)
    (f : C → A → ℝ) :
    (μ.map q).expect (fun c ↦ (conditionalAction μ q π c).expect (f c)) =
      μ.expect (fun s ↦ (π s).expect (f (q s))) := by
  rw [FinDist.expect_eq_sum]
  simp only [conditionalAction, FinDist.expect_finMixture, smul_eq_mul]
  have ht (c : C) : (μ.map q).pmf c *
      (μ.conditionalOnOrSelf {s | q s = c}).expect (fun s ↦ (π s).expect (f c)) =
      μ.expect (fun s ↦ if q s = c then (π s).expect (f c) else 0) := by
    rw [map_mass_eq_fiber]
    exact μ.probEvent_smul_expect_conditionalOnOrSelf {s | q s = c}
      (fun s ↦ (π s).expect (f c))
  rw [Finset.sum_congr rfl (fun c _ ↦ ht c)]
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (q s)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- The native law update under a randomized action policy. -/
def mixedLawStep (M : Model S A) (μ : FinDist S) (π : S → FinDist A) : FinDist S :=
  FinDist.finMixture μ (fun s ↦ FinDist.finMixture (π s) (M.row s))

/-- A mixed action policy is feasible when every charged action is available. -/
def MixedFeasible (M : Model S A) (π : S → FinDist A) : Prop :=
  ∀ s a, (π s).pmf a ≠ 0 → a ∈ M.menu s

variable {M : Model S A} {Q : Model C A} {q : S → C}

/-- The conditional action law is feasible at every positive-mass coarse
state. No feasibility claim is needed at a zero-mass state. -/
theorem IsStateAggregation.conditionalAction_feasible (h : IsStateAggregation M Q q)
    (μ : FinDist S) {π : S → FinDist A} (hπ : MixedFeasible M π)
    (c : C) (hc : (μ.map q).pmf c ≠ 0) (a : A)
    (ha : (conditionalAction μ q π c).pmf a ≠ 0) :
    a ∈ Q.menu c := by
  by_contra hbad
  apply ha
  rw [conditionalAction, FinDist.finMixture_pmf]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : q s = c
  · have hp : (π s).pmf a = 0 := by
      by_contra hp
      exact hbad (by rw [← hs, ← h.menu_eq s]; exact hπ s a hp)
    rw [hp, mul_zero]
  · have hz := μ.probEvent_mul_conditionalOnOrSelf_apply {t | q t = c} s
    have hzero : μ.probEvent {t | q t = c} *
        (μ.conditionalOnOrSelf {t | q t = c}).pmf s = 0 := by
      simpa [hs] using hz
    have hc' : μ.probEvent {t | q t = c} ≠ 0 := map_mass_eq_fiber μ q c ▸ hc
    rw [(mul_eq_zero.mp hzero).resolve_left hc', zero_mul]

private theorem IsStateAggregation.mixed_row_map (h : IsStateAggregation M Q q)
    {π : S → FinDist A} (hπ : MixedFeasible M π) (s : S) :
    (FinDist.finMixture (π s) (M.row s)).map q =
      FinDist.finMixture (π s) (Q.row (q s)) := by
  rw [FinDist.map_eq_finMixture, FinDist.finMixture_assoc]
  exact FinDist.finMixture_congr fun a ha ↦ h.row_eq s a (hπ s a ha)

/-- The next projected marginal under a fine mixed policy is the next
coarse marginal under its law-dependent conditional action mixture. -/
theorem IsStateAggregation.mixedLawStep_map (h : IsStateAggregation M Q q)
    (μ : FinDist S) {π : S → FinDist A} (hπ : MixedFeasible M π) :
    (mixedLawStep M μ π).map q =
      mixedLawStep Q (μ.map q) (conditionalAction μ q π) := by
  apply FinDist.ext
  intro c
  let f : C → ℝ := fun b ↦ if b = c then 1 else 0
  have hmass (d : FinDist C) : d.expect f = d.pmf c := by
    simp [FinDist.expect_eq_sum, f, smul_eq_mul, mul_ite]
  rw [← hmass, ← hmass, FinDist.expect_map]
  simp only [mixedLawStep, FinDist.expect_finMixture]
  rw [conditionalAction_expect]
  apply congrArg μ.expect
  funext s
  have he := congrArg (fun d : FinDist C ↦ d.expect f) (h.mixed_row_map hπ s)
  simpa only [FinDist.expect_map, FinDist.expect_finMixture] using he

/-- The same coarse action law preserves the expected native Bellman score
for any coarse continuation and any nonnegative discount. -/
theorem IsStateAggregation.mixed_score_expect (h : IsStateAggregation M Q q)
    (μ : FinDist S) {π : S → FinDist A} (hπ : MixedFeasible M π)
    (β : ℝ≥0) (v : C → ℝ) :
    μ.expect (fun s ↦ (π s).expect (score M β (v ∘ q) s)) =
      (μ.map q).expect (fun c ↦ (conditionalAction μ q π c).expect (score Q β v c)) := by
  rw [conditionalAction_expect]
  apply congrArg μ.expect
  funext s
  rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hp : 0 < (π s).pmf a := by simpa [FinDist.support] using ha
  rw [h.score_comp β v s a (hπ s a hp.ne')]

/-- Finite-time marginal evolution under a possibly time-varying mixed policy. -/
def mixedEvolution (M : Model S A) (π : ℕ → S → FinDist A)
    (μ : FinDist S) : ℕ → FinDist S
  | 0 => μ
  | n + 1 => mixedLawStep M (mixedEvolution M π μ n) (π n)

/-- At each step, conditioning on the actual fine marginal gives an exact
coarse marginal evolution for a fixed initial law. No fixed-policy or
full-history equivalence is claimed. -/
theorem IsStateAggregation.mixedEvolution_map (h : IsStateAggregation M Q q)
    (μ : FinDist S) (π : ℕ → S → FinDist A) (hπ : ∀ n, MixedFeasible M (π n))
    (n : ℕ) :
    (mixedEvolution M π μ n).map q =
      mixedEvolution Q
        (fun t ↦ conditionalAction (mixedEvolution M π μ t) q (π t)) (μ.map q) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mixedEvolution, mixedEvolution, h.mixedLawStep_map _ (hπ n), ← ih]

end MathEconLib.DynamicProgramming.StochasticBellman
