/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib
import Mathlib.Tactic.Ring

/-!
# Exact cancellation in a finite coupling

For a joint mass table J with marginals p and q, the diagonal is the mass that stays.
Each category has the same hidden excess in its inflow and its outflow. Their common
excess sums to the entire gap in the total variation coupling inequality.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.CouplingCancellation

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The error in inferring outflow from the observed fall in a share is exactly
the smaller of gross inflow and gross outflow. -/
theorem hidden (a b d : ℝ) :
    (a - d) - max (a - b) 0 = min (a - d) (b - d) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left (sub_le_sub_right h d), sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right (sub_le_sub_right h d)]
    ring

/-- A joint mass table loses exactly the sum of the within-category cancellations. -/
theorem gap (p q : FinDist C) (J : C → C → ℝ)
    (row : ∀ i, ∑ j, J i j = p.pmf i) (col : ∀ j, ∑ i, J i j = q.pmf j) :
    (∑ i, ∑ j, if i = j then 0 else J i j) - p.tv q =
      ∑ i, min (p.pmf i - J i i) (q.pmf i - J i i) := by
  have off (i : C) : (∑ j, if i = j then 0 else J i j) = p.pmf i - J i i := by
    rw [← row i, eq_sub_iff_add_eq]
    have diag : (∑ j, if i = j then J i j else 0) = J i i := by simp
    rw [← diag]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : i = j <;> simp [h]
  have balance : (∑ i, p.pmf i) = ∑ i, q.pmf i := by
    simp_rw [← row, ← col]
    exact Finset.sum_comm
  have localEq (i : C) :
      |p.pmf i - q.pmf i| =
      p.pmf i + q.pmf i - 2 * J i i - 2 * min (p.pmf i - J i i) (q.pmf i - J i i) := by
    rcases le_total (p.pmf i) (q.pmf i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (sub_le_sub_right h _)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (sub_le_sub_right h _)]
      ring
  unfold FinDist.tv
  simp_rw [off, localEq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, balance]
  ring

/-- One category's hidden flow is bounded by the entire observable gap. -/
theorem hidden_le_gap (p q : FinDist C) (J : C → C → ℝ) (hn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j = p.pmf i) (col : ∀ j, ∑ i, J i j = q.pmf j) (c : C) :
    (p.pmf c - J c c) - max (p.pmf c - q.pmf c) 0 ≤
      (∑ i, ∑ j, if i = j then 0 else J i j) - p.tv q := by
  rw [hidden, gap p q J row col]
  apply Finset.single_le_sum _ (Finset.mem_univ c)
  intro i _
  apply le_min
  · rw [sub_nonneg, ← row]
    exact Finset.single_le_sum (fun j _ ↦ hn i j) (Finset.mem_univ i)
  · rw [sub_nonneg, ← col]
    exact Finset.single_le_sum (fun j _ ↦ hn j i) (Finset.mem_univ i)

end MathEconLibTest.CouplingCancellation
