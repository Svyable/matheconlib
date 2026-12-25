/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ConstrainedOccupancy
public import MathEconLib.ForMathlib.LinearProgramming
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong duality for finite discounted constrained control

`ConstrainedOccupancy` proves that a complementary primal-dual pair certifies an optimal
randomized policy under resource budgets (`policyOf_optimal_of_certificate`). This file
proves the converse: whenever the budgets can be met at all, such a certificate exists. The
occupation-measure program of a finite constrained Markov decision process (Altman, 1999) is a
finite linear program, so strong duality holds with **no constraint qualification**: no
Slater point, no strict feasibility, only feasibility.

* `exists_certificate`: if some point of the Bellman flow polytope meets every budget, there
  is a primal point, a vector of nonnegative prices and a value table that are feasible and
  complementary, so `policyOf_optimal_of_certificate` applies.
* `exists_optimal_prices`: for every feasible budget vector, some nonnegative price vector
  minimizes the Lagrangian bound (normalized optimal Lagrangian value plus priced budgets),
  and its bound equals the constrained optimum, attained by a randomized stationary policy.
* `not_feasible_iff_unbounded`: the feasibility hypothesis is exactly what is needed. The
  budgets cannot be met if and only if the Lagrangian bound is unbounded below over
  nonnegative prices, so no optimal price exists without it.
* The polyhedron is load-bearing too. In the nonpolyhedral concave program "maximize `√x`
  over `x ≥ 0` subject to `x ≤ 0`" the budget is feasible and the Lagrangian bounds approach
  the value `0`, but no finite price attains it (`MathEconLibExamples`,
  `ConstrainedDualityFalsifier`). Attainment here comes from the finite occupation-measure
  polyhedron through Farkas' lemma.

The proof reads the occupation-measure program as a finite linear program over the feasible
state-action pairs and applies the finite strong duality of `LinearProgramming`, which rests
on Farkas' lemma. Its dual constraint is exactly nonnegativity of the Lagrangian Bellman
slack, and its dual objective is exactly `dualBound`.

## References

* Eitan Altman (1999), *Constrained Markov Decision Processes*, Chapman and Hall/CRC.
* Alexander Schrijver (1986), *Theory of Linear and Integer Programming*, Wiley.

## Tags

constrained Markov decision process, strong duality, shadow prices, Lagrangian relaxation,
complementary slackness
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)
variable {ι : Type*} [Fintype ι]

/-! ### The occupation-measure program as a finite linear program -/

/-- Feasible state-action pairs: the coordinates of the occupation-measure program. -/
abbrev FeasiblePair : Type _ := (s : S) × D.Menu s

open scoped Classical in
/-- The flow constraint matrix: row `t`, column `(s, a)` is `𝟙[s = t] - β P(t | s, a)`. -/
def flowMatrix (β : ℝ≥0) (t : S) (j : D.FeasiblePair) : ℝ :=
  (if j.1 = t then 1 else 0) - β * D.transitionProb j.1 j.2.1 t

/-- The flow right-hand side `(1 - β) ν`. -/
def flowRhs (ν : FinDist S) (β : ℝ≥0) (t : S) : ℝ := (1 - (β : ℝ)) * ν.pmf t

/-- The resource-use matrix on feasible pairs. -/
def costMatrix (c : ι → S → A → ℝ) (k : ι) (j : D.FeasiblePair) : ℝ := c k j.1 j.2.1

/-- The reward vector on feasible pairs. -/
def rewardVec (j : D.FeasiblePair) : ℝ := D.reward j.1 j.2.1

/-- Restrict a table to feasible pairs. -/
def restrict (x : S → A → ℝ) (j : D.FeasiblePair) : ℝ := x j.1 j.2.1

open scoped Classical in
/-- Extend a vector on feasible pairs by zero off the menus. -/
def extend (y : D.FeasiblePair → ℝ) (s : S) (a : A) : ℝ :=
  if h : a ∈ D.feasible s then y ⟨s, a, h⟩ else 0

theorem restrict_extend (y : D.FeasiblePair → ℝ) : D.restrict (D.extend y) = y := by
  funext ⟨s, a, h⟩
  simp [restrict, extend, h]

/-- The occupancy-weighted total is a sum over feasible pairs. -/
theorem pair_eq_sum (x g : S → A → ℝ) :
    D.pair x g = ∑ j : D.FeasiblePair, D.restrict x j * g j.1 j.2.1 := by
  unfold pair
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans (D.sum_menu s fun b ↦ x s b.1 * g s b.1)
  simp [ha]

open scoped Classical in
theorem pair_indicator (x : S → A → ℝ) (t : S) :
    D.pair x (fun s _ ↦ if s = t then 1 else 0) = D.stateMass x t := by
  unfold pair stateMass
  rw [Finset.sum_eq_single t (fun s _ hs ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hs])
    (by simp)]
  simp

theorem pair_transition (x : S → A → ℝ) (t : S) :
    ∑ s, ∑ a ∈ D.feasible s, x s a * D.transitionProb s a t =
      D.pair x (fun s a ↦ D.transitionProb s a t) := rfl

theorem sum_flowMatrix_restrict (β : ℝ≥0) (x : S → A → ℝ) (t : S) :
    ∑ j, D.flowMatrix β t j * D.restrict x j =
      D.stateMass x t - β * ∑ s, ∑ a ∈ D.feasible s, x s a * D.transitionProb s a t := by
  rw [← D.pair_indicator x t, D.pair_transition, D.pair_eq_sum, D.pair_eq_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [flowMatrix]
  ring

theorem sum_flowMatrix_extend (β : ℝ≥0) (y : D.FeasiblePair → ℝ) (t : S) :
    ∑ j, D.flowMatrix β t j * y j = D.stateMass (D.extend y) t -
      β * ∑ s, ∑ a ∈ D.feasible s, D.extend y s a * D.transitionProb s a t := by
  have h := D.sum_flowMatrix_restrict β (D.extend y) t
  rwa [D.restrict_extend] at h

omit [Fintype ι] in
theorem sum_costMatrix_restrict (c : ι → S → A → ℝ) (x : S → A → ℝ) (k : ι) :
    ∑ j, D.costMatrix c k j * D.restrict x j = D.pair x (c k) := by
  rw [D.pair_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [Fintype ι] in
theorem sum_costMatrix_extend (c : ι → S → A → ℝ) (y : D.FeasiblePair → ℝ) (k : ι) :
    ∑ j, D.costMatrix c k j * y j = D.pair (D.extend y) (c k) := by
  rw [← D.sum_costMatrix_restrict, D.restrict_extend]

theorem sum_rewardVec_extend (y : D.FeasiblePair → ℝ) :
    ∑ j, D.rewardVec j * y j = D.pair (D.extend y) D.reward := by
  rw [D.pair_eq_sum, D.restrict_extend]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

open scoped Classical in
theorem sum_mul_flowMatrix (β : ℝ≥0) (v : S → ℝ) (j : D.FeasiblePair) :
    ∑ t, v t * D.flowMatrix β t j = v j.1 - β * D.expectedContinuation v j.1 j.2.1 := by
  have h : ∀ t, v t * D.flowMatrix β t j =
      (if j.1 = t then v t else 0) - β * (D.transitionProb j.1 j.2.1 t * v t) := fun t ↦ by
    unfold flowMatrix
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    expectedContinuation, Finset.mul_sum]

/-- The dual constraint row of the linear program is reward plus Lagrangian Bellman slack. -/
theorem dualRow_eq (β : ℝ≥0) (c : ι → S → A → ℝ) (p : ι → ℝ) (v : S → ℝ)
    (j : D.FeasiblePair) :
    ∑ t, v t * D.flowMatrix β t j + ∑ k, p k * D.costMatrix c k j =
      D.rewardVec j + D.slack β c p v j.1 j.2.1 := by
  rw [D.sum_mul_flowMatrix, D.slack_eq]
  simp only [costMatrix, rewardVec]
  ring

omit [Fintype ι] in
/-- Primal feasibility of the constrained problem is primal feasibility of the program. -/
theorem lpPrimalFeasible_restrict {ν : FinDist S} {β : ℝ≥0} {c : ι → S → A → ℝ} {b : ι → ℝ}
    {x : S → A → ℝ} (hx : D.PrimalFeasible ν β c b x) :
    LinearProgramming.PrimalFeasible (D.flowMatrix β) (flowRhs ν β) (D.costMatrix c) b
      (D.restrict x) := by
  refine ⟨fun j ↦ hx.1.nonneg _ _, fun t ↦ ?_, fun k ↦ ?_⟩
  · rw [D.sum_flowMatrix_restrict, hx.1.flow t]
    unfold flowRhs
    ring
  · rw [D.sum_costMatrix_restrict]
    exact hx.2 k

omit [Fintype ι] in
/-- A primal feasible point of the program extends to a primal feasible occupancy. -/
theorem primalFeasible_extend {ν : FinDist S} {β : ℝ≥0} {c : ι → S → A → ℝ} {b : ι → ℝ}
    {y : D.FeasiblePair → ℝ}
    (hy : LinearProgramming.PrimalFeasible (D.flowMatrix β) (flowRhs ν β) (D.costMatrix c) b
      y) :
    D.PrimalFeasible ν β c b (D.extend y) := by
  obtain ⟨hy0, hA, hC⟩ := hy
  refine ⟨⟨fun s a ↦ ?_, fun s a ha ↦ ?_, fun t ↦ ?_⟩, fun k ↦ ?_⟩
  · unfold extend
    split_ifs
    exacts [hy0 _, le_rfl]
  · simp [extend, ha]
  · have h := hA t
    rw [D.sum_flowMatrix_extend] at h
    unfold flowRhs at h
    linarith
  · rw [← D.sum_costMatrix_extend]
    exact hC k

/-- Dual feasibility of the constrained problem is dual feasibility of the program. -/
theorem dualFeasible_iff (β : ℝ≥0) (c : ι → S → A → ℝ) (p : ι → ℝ) (v : S → ℝ) :
    D.DualFeasible β c p v ↔
      LinearProgramming.DualFeasible (D.flowMatrix β) (D.costMatrix c) D.rewardVec v p := by
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, fun j ↦ ?_⟩
    rw [D.dualRow_eq]
    linarith [hs j.1 j.2.1 j.2.2]
  · rintro ⟨hp, hs⟩
    refine ⟨hp, fun s a ha ↦ ?_⟩
    have h := hs ⟨s, a, ha⟩
    rw [D.dualRow_eq] at h
    change D.rewardVec ⟨s, a, ha⟩ ≤ D.rewardVec ⟨s, a, ha⟩ + D.slack β c p v s a at h
    linarith

/-- The dual objective of the program is `dualBound`. -/
theorem dualObjective_eq_dualBound (ν : FinDist S) (β : ℝ≥0) (b p : ι → ℝ) (v : S → ℝ) :
    LinearProgramming.dualObjective (flowRhs ν β) b v p = dualBound ν β b p v := by
  unfold LinearProgramming.dualObjective dualBound flowRhs
  rw [FinDist.expect_eq_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_eq_mul]; ring

/-! ### Strong duality -/

/-- **Strong duality for finite discounted constrained control.** If some point of the
Bellman flow polytope meets every budget, then there is a primal feasible point, a dual
certificate (nonnegative prices and a value table with nonnegative Lagrangian Bellman slack)
and complementary slackness between them. No Slater condition is assumed. -/
theorem exists_certificate {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1) {c : ι → S → A → ℝ}
    {b : ι → ℝ} (hfeas : ∃ x, D.PrimalFeasible ν β c b x) :
    ∃ xstar p v, D.PrimalFeasible ν β c b xstar ∧ D.DualFeasible β c p v ∧
      D.ComplementarySlack β c b p v xstar := by
  obtain ⟨x, hx⟩ := hfeas
  have hp : ∃ y, LinearProgramming.PrimalFeasible (D.flowMatrix β) (flowRhs ν β)
      (D.costMatrix c) b y := ⟨_, D.lpPrimalFeasible_restrict hx⟩
  have hd : ∃ v p, LinearProgramming.DualFeasible (D.flowMatrix β) (D.costMatrix c)
      D.rewardVec v p :=
    ⟨_, _, (D.dualFeasible_iff β c _ _).1
      (D.dualFeasible_lagrangian_optimalValue β hβ c (p := fun _ ↦ 0) fun _ ↦ le_rfl)⟩
  obtain ⟨y, v, p, hy, hdy, heq⟩ := LinearProgramming.exists_optimal_of_feasible hp hd
  have hxstar := D.primalFeasible_extend hy
  have hdual := (D.dualFeasible_iff β c p v).2 hdy
  refine ⟨D.extend y, p, v, hxstar, hdual, (D.pair_eq_dualBound_iff hxstar hdual).1 ?_⟩
  rw [← D.sum_rewardVec_extend, ← dualObjective_eq_dualBound]
  exact heq

/-- The Lagrangian bound of a price vector: the normalized optimal value of the Lagrangian
problem plus the priced budgets. -/
def lagrangianBound (ν : FinDist S) (β : ℝ≥0) (hβ : β < 1) (c : ι → S → A → ℝ) (b p : ι → ℝ) :
    ℝ :=
  dualBound ν β b p ((D.lagrangian c p).optimalValue β hβ)

/-- The optimal value of the Lagrangian problem is the least table with nonnegative
Lagrangian Bellman slack. -/
theorem optimalValue_lagrangian_le {β : ℝ≥0} (hβ : β < 1) {c : ι → S → A → ℝ} {p : ι → ℝ}
    {v : S → ℝ} (hd : D.DualFeasible β c p v) (s : S) :
    (D.lagrangian c p).optimalValue β hβ s ≤ v s := by
  rw [← (D.lagrangian c p).policyValue_greedyPolicy_optimalValue β hβ]
  refine (D.lagrangian c p).policyValue_le_of_policyOperator_le _ β hβ (fun t ↦ ?_) s
  have hmem : (D.lagrangian c p).greedyPolicy β ((D.lagrangian c p).optimalValue β hβ) t ∈
      D.feasible t := (D.lagrangian c p).greedyPolicy_feasible β _ t
  have h := hd.2 t _ hmem
  rw [D.slack_eq] at h
  change (D.reward t _ - ∑ k, p k * c k t _) + (β : ℝ) * D.expectedContinuation v t _ ≤ v t
  linarith

/-- The Lagrangian bound of a price vector is the least dual objective among its
certificates. -/
theorem lagrangianBound_le_dualBound {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1)
    {c : ι → S → A → ℝ} {b p : ι → ℝ} {v : S → ℝ} (hd : D.DualFeasible β c p v) :
    D.lagrangianBound ν β hβ c b p ≤ dualBound ν β b p v := by
  unfold lagrangianBound dualBound
  have h1 := ν.expect_mono _ _ (D.optimalValue_lagrangian_le hβ hd)
  have h2 : 0 ≤ 1 - (β : ℝ) := by
    have : (β : ℝ) < 1 := by exact_mod_cast hβ
    linarith
  linarith [mul_le_mul_of_nonneg_left h1 h2]

/-- **Weak duality for the Lagrangian bound.** -/
theorem pair_le_lagrangianBound {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1) {c : ι → S → A → ℝ}
    {b p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) {x : S → A → ℝ} (hx : D.PrimalFeasible ν β c b x) :
    D.pair x D.reward ≤ D.lagrangianBound ν β hβ c b p :=
  D.pair_le_dualBound hx (D.dualFeasible_lagrangian_optimalValue β hβ c hp)

/-- **Optimal prices exist.** For every feasible budget vector some nonnegative price vector
minimizes the Lagrangian bound, and its bound equals the largest normalized discounted
reward of a randomized stationary policy that meets the budgets, attained by the policy read
off an optimal occupancy. -/
theorem exists_optimal_prices {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1) {c : ι → S → A → ℝ}
    {b : ι → ℝ} (hfeas : ∃ x, D.PrimalFeasible ν β c b x) :
    ∃ p : ι → ℝ, (∀ k, 0 ≤ p k) ∧
      (∀ q : ι → ℝ, (∀ k, 0 ≤ q k) →
        D.lagrangianBound ν β hβ c b p ≤ D.lagrangianBound ν β hβ c b q) ∧
      ∃ π : ∀ s, FinDist (D.Menu s),
        (∀ k, (1 - (β : ℝ)) * ν.expect (D.randomizedValue π (c k) β hβ) ≤ b k) ∧
        (1 - (β : ℝ)) * ν.expect (D.randomizedValue π D.reward β hβ) =
          D.lagrangianBound ν β hβ c b p ∧
        ∀ π' : ∀ s, FinDist (D.Menu s),
          (∀ k, (1 - (β : ℝ)) * ν.expect (D.randomizedValue π' (c k) β hβ) ≤ b k) →
            (1 - (β : ℝ)) * ν.expect (D.randomizedValue π' D.reward β hβ) ≤
              (1 - (β : ℝ)) * ν.expect (D.randomizedValue π D.reward β hβ) := by
  obtain ⟨xstar, p, v, hx, hd, hcs⟩ := D.exists_certificate hβ hfeas
  have hgap := (D.pair_eq_dualBound_iff hx hd).2 hcs
  have hlow := D.pair_le_lagrangianBound hβ hd.1 hx
  have hup := D.lagrangianBound_le_dualBound (ν := ν) (b := b) hβ hd
  have heq : D.pair xstar D.reward = D.lagrangianBound ν β hβ c b p := by linarith
  obtain ⟨hbud, hopt⟩ := D.policyOf_optimal_of_certificate hβ hx hd hcs D.defaultPolicy
  have hval : (1 - (β : ℝ)) * ν.expect
      (D.randomizedValue (D.policyOf xstar hx.1.nonneg D.defaultPolicy) D.reward β hβ) =
        D.pair xstar D.reward := by
    rw [← pair_occupancyMeasure, D.occupancyMeasure_policyOf hβ hx.1]
  refine ⟨p, hd.1, fun q hq ↦ ?_, D.policyOf xstar hx.1.nonneg D.defaultPolicy, hbud,
    hval.trans heq, hopt⟩
  rw [← heq]
  exact D.pair_le_lagrangianBound hβ hq hx

/-- **The feasibility hypothesis is exact.** The budgets cannot be met by any randomized
stationary policy (equivalently, by any point of the Bellman flow polytope) if and only if
the Lagrangian bound is unbounded below over nonnegative prices. In particular no optimal
price vector exists for an infeasible budget. -/
theorem not_feasible_iff_unbounded {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1)
    {c : ι → S → A → ℝ} {b : ι → ℝ} :
    (¬ ∃ x, D.PrimalFeasible ν β c b x) ↔
      ∀ M : ℝ, ∃ q : ι → ℝ, (∀ k, 0 ≤ q k) ∧ D.lagrangianBound ν β hβ c b q < M := by
  constructor
  · intro h M
    have hlp : ¬ ∃ y, LinearProgramming.PrimalFeasible (D.flowMatrix β) (flowRhs ν β)
        (D.costMatrix c) b y := fun ⟨_, hy⟩ ↦ h ⟨_, D.primalFeasible_extend hy⟩
    obtain ⟨v', p', hray, hneg⟩ := LinearProgramming.not_primalFeasible_iff_exists_ray.1 hlp
    have hd0 := (D.dualFeasible_iff β c _ _).1
      (D.dualFeasible_lagrangian_optimalValue β hβ c (p := fun _ ↦ 0) fun _ ↦ le_rfl)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = LinearProgramming.dualObjective (flowRhs ν β) b v' p' :=
      ⟨_, rfl⟩
    obtain ⟨d0, hd0def⟩ : ∃ d0, d0 = LinearProgramming.dualObjective (flowRhs ν β) b
        ((D.lagrangian c fun _ ↦ 0).optimalValue β hβ) (fun _ ↦ 0) := ⟨_, rfl⟩
    rw [← hρ] at hneg
    obtain ⟨τ, hτdef⟩ : ∃ τ, τ = |d0 - M| / (-ρ) + 1 := ⟨_, rfl⟩
    have hτ : 0 ≤ τ := by
      rw [hτdef]
      have : 0 ≤ |d0 - M| / (-ρ) := div_nonneg (abs_nonneg _) (by linarith)
      linarith
    have hdτ := LinearProgramming.dualFeasible_add_ray hd0 hray hτ
    have hle := D.lagrangianBound_le_dualBound (ν := ν) (b := b) hβ
      ((D.dualFeasible_iff β c _ _).2 hdτ)
    rw [← dualObjective_eq_dualBound, LinearProgramming.dualObjective_add_ray, ← hρ,
      ← hd0def] at hle
    refine ⟨_, ((D.dualFeasible_iff β c _ _).2 hdτ).1, lt_of_le_of_lt hle ?_⟩
    have hne : -ρ ≠ 0 := by linarith
    have h1 : |d0 - M| / (-ρ) * (-ρ) = |d0 - M| := div_mul_cancel₀ _ hne
    have hτρ : τ * ρ = -(|d0 - M| / (-ρ) * (-ρ)) + ρ := by rw [hτdef]; ring
    rw [h1] at hτρ
    have := le_abs_self (d0 - M)
    linarith
  · rintro h ⟨x, hx⟩
    obtain ⟨q, hq, hlt⟩ := h (D.pair x D.reward)
    have := D.pair_le_lagrangianBound hβ hq hx
    linarith

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
