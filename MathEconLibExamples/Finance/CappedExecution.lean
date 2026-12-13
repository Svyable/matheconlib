/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Risk-neutral liquidation with participation caps

In each time bucket, selling `x i` units incurs temporary impact `a i * x i ^ 2`.
The cap can be set to participation rate times forecast market volume. There is
no timing risk, fixed fee, price drift or cross-bucket impact in this example.

The quadratic cost is motivated by R. Almgren and N. Chriss, *Optimal Execution
of Portfolio Transactions*, Journal of Risk 3(2), 2000. Here the bucket coefficients
may differ, and each trade faces an explicit upper bound.
-/

@[expose] public section

namespace MathEconLib.Examples.CappedExecution

open Finset

variable {ι : Type*} [Fintype ι]

/-- Temporary price impact times the number of units sold. -/
noncomputable def cost (a x : ι → ℝ) : ℝ := ∑ i, a i * x i ^ 2

/-- No purchases, no cap violations, and complete liquidation. -/
def Feasible (c : ι → ℝ) (q : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ c i) ∧ ∑ i, x i = q

/-- A common half-marginal cost for the unconstrained buckets. -/
noncomputable def clipped (a c : ι → ℝ) (p : ℝ) (i : ι) : ℝ := min (c i) (p / a i)

variable {a c x y : ι → ℝ} {q p : ℝ}

/-- Every feasible order size can be filled at some common level. At full capacity
the level can be nonunique even though the executed quantities are unique. -/
theorem exists_level (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i)
    (hq : 0 ≤ q) (hcap : q ≤ ∑ i, c i) :
    ∃ p : ℝ, 0 ≤ p ∧ Feasible c q (clipped a c p) := by
  let b := ∑ i, c i * a i
  have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ c i * a i :=
    fun i _ ↦ mul_nonneg (hc i) (ha i).le
  have hb : 0 ≤ b := sum_nonneg hnn
  let f := fun p : ℝ ↦ ∑ i, clipped a c p i
  have hcont : Continuous f := by
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.min (continuous_id.div_const (a i))
  have hzero : f 0 = 0 := sum_eq_zero fun i _ ↦ by
    simp only [clipped, zero_div, min_eq_right (hc i)]
  have hfull : f b = ∑ i, c i := by
    refine sum_congr rfl fun i hi ↦ min_eq_left ?_
    exact (le_div_iff₀ (ha i)).mpr (single_le_sum hnn hi)
  obtain ⟨p, hp, hfill⟩ := intermediate_value_Icc hb hcont.continuousOn
    (show q ∈ Set.Icc (f 0) (f b) by rw [hzero, hfull]; exact ⟨hq, hcap⟩)
  exact ⟨p, hp.1, fun i ↦ ⟨le_min (hc i) (div_nonneg hp.1 (ha i).le), min_le_left _ _⟩, hfill⟩

private theorem bucket_bound {a c p y : ℝ} (ha : 0 < a) (hy : y ≤ c) :
    let x := min c (p / a)
    a * x ^ 2 + a * (y - x) ^ 2 + 2 * p * (y - x) ≤ a * y ^ 2 := by
  dsimp only
  rcases le_total c (p / a) with h | h
  · rw [min_eq_left h]
    have hs := mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ ha).mp h)) (sub_nonneg.mpr hy)
    linarith
  · rw [min_eq_right h]
    have he : p / a * a = p := div_mul_cancel₀ _ ha.ne'
    nlinarith only [congrArg (fun t ↦ t * (y - p / a)) he]

/-- The cost premium covers the impact-weighted squared distance from the schedule.
The linear terms sum to zero because both schedules sell the same quantity. -/
theorem cost_certificate (ha : ∀ i, 0 < a i) (hx : Feasible c q (clipped a c p))
    (hy : Feasible c q y) :
    cost a (clipped a c p) + ∑ i, a i * (y i - clipped a c p i) ^ 2 ≤ cost a y := by
  have hb := sum_le_sum (s := univ) fun i _ ↦ bucket_bound (p := p) (ha i) (hy.1 i).2
  change (∑ i, (a i * clipped a c p i ^ 2 + a i * (y i - clipped a c p i) ^ 2 +
    2 * p * (y i - clipped a c p i))) ≤ cost a y at hb
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hy.2, hx.2,
    sub_self, mul_zero, add_zero] at hb
  exact hb

/-- A feasible clipped schedule beats every distinct feasible schedule strictly. -/
theorem strictly_cheaper (ha : ∀ i, 0 < a i) (hx : Feasible c q (clipped a c p))
    (hy : Feasible c q y) (hne : y ≠ clipped a c p) :
    cost a (clipped a c p) < cost a y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ j, a j * (y j - clipped a c p j) ^ 2 := by
    apply lt_of_lt_of_le _ (single_le_sum
      (fun j _ ↦ mul_nonneg (ha j).le (sq_nonneg (y j - clipped a c p j))) (mem_univ i))
    exact mul_pos (ha i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hpos) (cost_certificate ha hx hy)

/-- Existence and uniqueness of the minimum-cost liquidation. -/
theorem existsUnique_minimizer (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i)
    (hq : 0 ≤ q) (hcap : q ≤ ∑ i, c i) :
    ∃! x, Feasible c q x ∧ ∀ y, Feasible c q y → cost a x ≤ cost a y := by
  obtain ⟨p, _, hx⟩ := exists_level ha hc hq hcap
  refine ⟨clipped a c p, ⟨hx, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rcases eq_or_ne y (clipped a c p) with rfl | h
    · exact le_rfl
    · exact (strictly_cheaper ha hx hy h).le
  · exact Classical.byContradiction fun h ↦ (strictly_cheaper ha hx hy.1 h).not_ge (hy.2 _ hx)

/-- Four units, impacts 1 and 4, caps 3 and 4. The cheaper bucket binds.
The optimum costs 13, versus 20 for two equal slices. -/
theorem uniform_loses :
    let a := fun i : Bool ↦ if i then (4 : ℝ) else 1
    let c := fun i : Bool ↦ if i then (4 : ℝ) else 3
    let x := clipped a c 4
    Feasible c 4 x ∧ Feasible c 4 (fun _ ↦ 2) ∧ cost a x = 13 ∧
    cost a (fun _ ↦ 2) = 20 ∧ ∀ y, Feasible c 4 y → y ≠ x → cost a x < cost a y := by
  intro a c x
  have hx : Feasible c 4 x := by
    norm_num [Feasible, x, clipped, c, a, Bool.forall_bool, min_def]
  refine ⟨hx, ?_, ?_, ?_, fun y hy h ↦ strictly_cheaper ?_ hx hy h⟩ <;>
    norm_num [Feasible, x, clipped, cost, c, a, Bool.forall_bool, min_def]

end MathEconLib.Examples.CappedExecution
