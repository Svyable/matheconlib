/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted welfare, Pareto optimality, and the Brier score

This module bridges two finite-dimensional welfare ideas. First, a feasible alternative that
maximizes a weighted sum of utilities with strictly positive weights is Pareto optimal, and a
nonempty finite feasible set therefore contains a Pareto optimal alternative. Second, the
quadratic (Brier) reward for reporting a distribution over finitely many outcomes is strictly
proper: under belief `p`, the unique expected-reward-maximizing report is `p` itself, with regret
exactly the squared distance between belief and report.

The bridge is the pooled-belief theorem. If finitely many agents have beliefs `p i` and positive
welfare weights `w i` summing to one, then the pooled belief `∑ i, w i • p i` is the unique
report maximizing weighted expected Brier reward. The welfare loss from any other report `q` is
exactly the squared distance from `q` to the pooled belief. In particular, by the positive-weight
theorem, the pooled report is Pareto optimal for the agents' expected Brier utilities: no other
report weakly improves every agent's expected score and strictly improves one agent's. This is
the finite prediction-market interpretation of the Brier score as a welfare potential.

The converse of the positive-weight theorem is false for arbitrary finite feasible sets:
unsupported Pareto optimal points need not maximize any weighted sum. A supporting-weight
converse requires convexity of the utility-possibility set and a separation argument, and is not
claimed here.

## Main definitions

* `ParetoImproves`, `IsParetoOptimal`, `IsWeaklyParetoOptimal`: Pareto comparisons of
  alternatives through a utility profile.
* `weightedWelfare`: The weighted sum of utilities.
* `brierReward`, `expectedBrier`: The quadratic scoring reward and its expectation.
* `pooledBelief`: The welfare-weighted average of agents' beliefs.

## Main statements

* `isParetoOptimal_of_weightedWelfare_max`: Positive-weight welfare maximizers are Pareto
  optimal.
* `exists_isParetoOptimal_of_finset`: A nonempty finite feasible set has a Pareto optimal point.
* `expectedBrier_eq`: Expected Brier reward is truthful reward minus squared regret.
* `expectedBrier_eq_self_iff`: The Brier reward is strictly proper.
* `weighted_expectedBrier_eq`: Weighted expected Brier reward decomposes into truthful reward,
  belief dispersion, and squared distance to the pooled belief.
* `pooledBelief_isParetoOptimal`: The pooled belief is a Pareto optimal report.

## References

Glenn W. Brier (1950), *Verification of Forecasts Expressed in Terms of Probability*,
Monthly Weather Review **78**(1), 1–3.
[DOI: 10.1175/1520-0493(1950)078<0001:VOFEIT>2.0.CO;2]
(https://doi.org/10.1175/1520-0493%281950%29078%3C0001%3AVOFEIT%3E2.0.CO%3B2)

Tilmann Gneiting and Adrian E. Raftery (2007), *Strictly Proper Scoring Rules, Prediction, and
Estimation*, Journal of the American Statistical Association **102**(477), 359–378.
[DOI: 10.1198/016214506000001437](https://doi.org/10.1198/016214506000001437)
-/

@[expose] public section

namespace MathEconLib.WelfareScoring

open MathEconLib.Probability

variable {I X : Type*}

/-- Alternative `y` Pareto-improves on `x` when every agent weakly prefers `y` and at least one
agent strictly prefers `y`. -/
def ParetoImproves (u : I → X → ℝ) (x y : X) : Prop :=
  (∀ i, u i x ≤ u i y) ∧ ∃ i, u i x < u i y

/-- A feasible alternative is Pareto optimal when no feasible alternative Pareto-improves on it. -/
def IsParetoOptimal (feasible : Set X) (u : I → X → ℝ) (x : X) : Prop :=
  x ∈ feasible ∧ ∀ y ∈ feasible, ¬ ParetoImproves u x y

/-- A feasible alternative is weakly Pareto optimal when no feasible alternative is strictly
preferred by every agent. -/
def IsWeaklyParetoOptimal (feasible : Set X) (u : I → X → ℝ) (x : X) : Prop :=
  x ∈ feasible ∧ ∀ y ∈ feasible, ¬ ∀ i, u i x < u i y

variable [Fintype I]

/-- Weighted welfare of an alternative: the weighted sum of the agents' utilities. -/
def weightedWelfare (w : I → ℝ) (u : I → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * u i x

/-- **Positive weights imply Pareto optimality.** A feasible maximizer of weighted welfare with
strictly positive weights admits no Pareto improvement. -/
theorem isParetoOptimal_of_weightedWelfare_max {feasible : Set X} {w : I → ℝ}
    {u : I → X → ℝ} {x : X} (hw : ∀ i, 0 < w i) (hx : x ∈ feasible)
    (hmax : ∀ y ∈ feasible, weightedWelfare w u y ≤ weightedWelfare w u x) :
    IsParetoOptimal feasible u x := by
  refine ⟨hx, fun y hy himp ↦ ?_⟩
  have hlt : weightedWelfare w u x < weightedWelfare w u y := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (himp.1 i) (hw i).le
    · obtain ⟨i, hi⟩ := himp.2
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hw i)⟩
  exact not_lt_of_ge (hmax y hy) hlt

/-- Nonnegative weights with at least one positive weight give weak Pareto optimality. -/
theorem isWeaklyParetoOptimal_of_weightedWelfare_max {feasible : Set X} {w : I → ℝ}
    {u : I → X → ℝ} {x : X} (hw : ∀ i, 0 ≤ w i) (hwpos : ∃ i, 0 < w i)
    (hx : x ∈ feasible)
    (hmax : ∀ y ∈ feasible, weightedWelfare w u y ≤ weightedWelfare w u x) :
    IsWeaklyParetoOptimal feasible u x := by
  refine ⟨hx, fun y hy hstrict ↦ ?_⟩
  have hlt : weightedWelfare w u x < weightedWelfare w u y := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hstrict i).le (hw i)
    · obtain ⟨i, hi⟩ := hwpos
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hstrict i) hi⟩
  exact not_lt_of_ge (hmax y hy) hlt

/-- A nonempty finite feasible set contains a Pareto optimal alternative: maximize the
equal-weight welfare function. -/
theorem exists_isParetoOptimal_of_finset {s : Finset X} (hs : s.Nonempty)
    {u : I → X → ℝ} :
    ∃ x ∈ s, IsParetoOptimal (s : Set X) u x := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (weightedWelfare (fun _ ↦ 1) u) hs
  refine ⟨x, hx, isParetoOptimal_of_weightedWelfare_max (fun _ ↦ one_pos)
    (by simpa using hx) fun y hy ↦ hmax y (by simpa using hy)⟩

variable {α : Type*} [Fintype α]

/-- The quadratic (Brier) reward for reporting distribution `q` when outcome `y` occurs. -/
def brierReward (q : FinDist α) (y : α) : ℝ :=
  2 * q.pmf y - ∑ a, (q.pmf a) ^ 2

/-- Expected Brier reward of report `q` under belief `p`. -/
def expectedBrier (p q : FinDist α) : ℝ :=
  ∑ y, p.pmf y * brierReward q y

/-- **Exact Brier regret.** Expected Brier reward equals the truthful reward
`∑ a, (p.pmf a) ^ 2` minus the squared distance between belief and report. -/
theorem expectedBrier_eq (p q : FinDist α) :
    expectedBrier p q =
      (∑ a, (p.pmf a) ^ 2) - ∑ a, (p.pmf a - q.pmf a) ^ 2 := by
  have hL : expectedBrier p q =
      2 * (∑ a, p.pmf a * q.pmf a) - ∑ a, (q.pmf a) ^ 2 := by
    simp only [expectedBrier, brierReward, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, p.sum_one, one_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hL, show (∑ a, (p.pmf a - q.pmf a) ^ 2) =
      ∑ a, ((p.pmf a) ^ 2 - 2 * (p.pmf a * q.pmf a) + (q.pmf a) ^ 2) from
    Finset.sum_congr rfl fun a _ ↦ by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Truthful expected Brier reward is the squared norm of the belief. -/
theorem expectedBrier_self (p : FinDist α) :
    expectedBrier p p = ∑ a, (p.pmf a) ^ 2 := by
  rw [expectedBrier_eq]
  simp

/-- No report beats truthful reporting under the Brier reward. -/
theorem expectedBrier_le_self (p q : FinDist α) :
    expectedBrier p q ≤ expectedBrier p p := by
  rw [expectedBrier_eq, expectedBrier_self]
  have hnonneg : 0 ≤ ∑ a, (p.pmf a - q.pmf a) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  linarith

/-- **Strict propriety of the Brier reward.** A report attains the truthful expected reward
if and only if it equals the belief. -/
theorem expectedBrier_eq_self_iff (p q : FinDist α) :
    expectedBrier p q = expectedBrier p p ↔ q = p := by
  constructor
  · intro h
    rw [expectedBrier_eq, expectedBrier_self] at h
    have hzero : ∑ a, (p.pmf a - q.pmf a) ^ 2 = 0 := by linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg (p.pmf a - q.pmf a))).mp hzero
    apply FinDist.ext
    intro a
    have ha := sq_eq_zero_iff.mp (heach a (Finset.mem_univ a))
    linarith
  · intro h
    rw [h]

/-- Any report different from the belief earns strictly less expected Brier reward. -/
theorem expectedBrier_lt_self_of_ne (p q : FinDist α) (h : q ≠ p) :
    expectedBrier p q < expectedBrier p p :=
  lt_of_le_of_ne (expectedBrier_le_self p q)
    (fun heq ↦ h ((expectedBrier_eq_self_iff p q).mp heq))

/-- The pooled belief: the welfare-weighted average of the agents' beliefs, for nonnegative
weights summing to one. -/
def pooledBelief (w : I → ℝ) (p : I → FinDist α) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) : FinDist α :=
  ⟨fun a ↦ ∑ i, w i * (p i).pmf a,
    fun a ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) ((p i).nonneg a), by
      show ∑ a, ∑ i, w i * (p i).pmf a = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
      exact hw1⟩

/-- The pooled belief assigns to each outcome the weighted average of the agents' masses. -/
theorem pooledBelief_pmf (w : I → ℝ) (p : I → FinDist α) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a : α) :
    (pooledBelief w p hw0 hw1).pmf a = ∑ i, w i * (p i).pmf a :=
  rfl

/-- Weighted variance decomposition around the weighted mean. -/
theorem weighted_sq_sub_eq {w x : I → ℝ} {q : ℝ} (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * (x i - q) ^ 2 =
      (∑ i, w i * (x i - ∑ j, w j * x j) ^ 2) + ((∑ j, w j * x j) - q) ^ 2 := by
  set m := ∑ j, w j * x j with hm
  have hexp : ∀ i, w i * (x i - q) ^ 2 =
      w i * (x i - m) ^ 2 + (2 * (m - q)) * (w i * (x i - m)) + w i * (m - q) ^ 2 :=
    fun i ↦ by ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hexp i), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hmid : ∑ i, w i * (x i - m) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hm, sub_self]
  rw [hmid, hw1]
  ring

/-- **Weighted Brier welfare decomposition.** Weighted expected Brier reward of a report `q`
equals weighted truthful reward, minus weighted belief dispersion around the pooled belief,
minus the squared distance from `q` to the pooled belief. -/
theorem weighted_expectedBrier_eq {w : I → ℝ} {p : I → FinDist α}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (q : FinDist α) :
    ∑ i, w i * expectedBrier (p i) q =
      (∑ i, w i * ∑ a, ((p i).pmf a) ^ 2) -
        (∑ i, w i * ∑ a, ((p i).pmf a - (pooledBelief w p hw0 hw1).pmf a) ^ 2) -
        ∑ a, ((pooledBelief w p hw0 hw1).pmf a - q.pmf a) ^ 2 := by
  have hswap : ∀ r : α → ℝ, ∑ i, w i * ∑ a, ((p i).pmf a - r a) ^ 2 =
      ∑ a, ∑ i, w i * ((p i).pmf a - r a) ^ 2 := by
    intro r
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hdisp : ∑ i, w i * ∑ a, ((p i).pmf a - q.pmf a) ^ 2 =
      (∑ i, w i * ∑ a, ((p i).pmf a - (pooledBelief w p hw0 hw1).pmf a) ^ 2) +
        ∑ a, ((pooledBelief w p hw0 hw1).pmf a - q.pmf a) ^ 2 := by
    rw [hswap q.pmf, hswap (pooledBelief w p hw0 hw1).pmf, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [pooledBelief_pmf]
      exact weighted_sq_sub_eq hw1
  have hexp : ∑ i, w i * expectedBrier (p i) q =
      (∑ i, w i * ∑ a, ((p i).pmf a) ^ 2) -
        ∑ i, w i * ∑ a, ((p i).pmf a - q.pmf a) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [expectedBrier_eq, mul_sub]
  rw [hexp, hdisp]
  ring

/-- The pooled belief maximizes weighted expected Brier reward among all reports. -/
theorem weighted_expectedBrier_le_pooled {w : I → ℝ} {p : I → FinDist α}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (q : FinDist α) :
    ∑ i, w i * expectedBrier (p i) q ≤
      ∑ i, w i * expectedBrier (p i) (pooledBelief w p hw0 hw1) := by
  rw [weighted_expectedBrier_eq hw0 hw1 q,
    weighted_expectedBrier_eq hw0 hw1 (pooledBelief w p hw0 hw1)]
  have hnonneg : 0 ≤ ∑ a, ((pooledBelief w p hw0 hw1).pmf a - q.pmf a) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hself : ∑ a, ((pooledBelief w p hw0 hw1).pmf a -
      (pooledBelief w p hw0 hw1).pmf a) ^ 2 = 0 := by simp
  rw [hself, sub_zero]
  linarith

/-- The pooled belief is the unique weighted-welfare-maximizing report: any other report
loses exactly its squared distance to the pooled belief. -/
theorem weighted_expectedBrier_eq_pooled_iff {w : I → ℝ} {p : I → FinDist α}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (q : FinDist α) :
    (∑ i, w i * expectedBrier (p i) q =
      ∑ i, w i * expectedBrier (p i) (pooledBelief w p hw0 hw1)) ↔
      q = pooledBelief w p hw0 hw1 := by
  constructor
  · intro h
    rw [weighted_expectedBrier_eq hw0 hw1 q,
      weighted_expectedBrier_eq hw0 hw1 (pooledBelief w p hw0 hw1)] at h
    have hself : ∑ a, ((pooledBelief w p hw0 hw1).pmf a -
        (pooledBelief w p hw0 hw1).pmf a) ^ 2 = 0 := by simp
    rw [hself, sub_zero] at h
    have hzero : ∑ a, ((pooledBelief w p hw0 hw1).pmf a - q.pmf a) ^ 2 = 0 := by
      linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg ((pooledBelief w p hw0 hw1).pmf a - q.pmf a))).mp hzero
    apply FinDist.ext
    intro a
    have ha := sq_eq_zero_iff.mp (heach a (Finset.mem_univ a))
    linarith
  · intro h
    rw [h]

/-- **Bridge theorem.** With strictly positive welfare weights summing to one, the pooled
belief is Pareto optimal for the agents' expected Brier utilities over all reports: no report
weakly improves every agent's expected score while strictly improving one agent's. -/
theorem pooledBelief_isParetoOptimal {w : I → ℝ} {p : I → FinDist α}
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) :
    IsParetoOptimal Set.univ (fun i q ↦ expectedBrier (p i) q)
      (pooledBelief w p (fun i ↦ (hw i).le) hw1) := by
  apply isParetoOptimal_of_weightedWelfare_max hw (Set.mem_univ _)
  intro q _
  exact weighted_expectedBrier_le_pooled (fun i ↦ (hw i).le) hw1 q

end MathEconLib.WelfareScoring
