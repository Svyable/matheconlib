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

/-- The entire TV gap is the L1 error of the outflow estimates from marginal changes. -/
theorem outflow_error (p q : FinDist C) (J : C → C → ℝ) (hn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j = p.pmf i) (col : ∀ j, ∑ i, J i j = q.pmf j) :
    (∑ i, |(p.pmf i - J i i) - max (p.pmf i - q.pmf i) 0|) =
      (∑ i, ∑ j, if i = j then 0 else J i j) - p.tv q := by
  rw [gap p q J row col]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hidden, abs_of_nonneg]
  apply le_min
  · rw [sub_nonneg, ← row]
    exact Finset.single_le_sum (fun j _ ↦ hn i j) (Finset.mem_univ i)
  · rw [sub_nonneg, ← col]
    exact Finset.single_le_sum (fun j _ ↦ hn j i) (Finset.mem_univ i)

omit [DecidableEq C] in
/-- Normalizing a nonnegative residual also works at total zero, since every entry then
vanishes. This avoids a separate construction for equal marginal laws. -/
private theorem normalize (a : C → ℝ) (ha : ∀ i, 0 ≤ a i) (i : C) :
    a i * (∑ j, a j) / (∑ j, a j) = a i := by
  by_cases h : (∑ j, a j) = 0
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ha j)).mp h i (Finset.mem_univ i)
    rw [hi, zero_mul, zero_div]
  · exact (div_eq_iff h).mpr rfl

/-- A coupling attaining the TV lower bound always exists. Keep the common mass on
the diagonal and couple the disjoint residuals by their normalized outer product. -/
theorem attainable (p q : FinDist C) :
    ∃ J : C → C → ℝ, (∀ i j, 0 ≤ J i j) ∧
      (∀ i, ∑ j, J i j = p.pmf i) ∧ (∀ j, ∑ i, J i j = q.pmf j) ∧
      (∀ i, J i i = min (p.pmf i) (q.pmf i)) ∧
      (∑ i, ∑ j, if i = j then 0 else J i j) = p.tv q := by
  let d := fun i ↦ min (p.pmf i) (q.pmf i)
  let a := fun i ↦ p.pmf i - d i
  let b := fun i ↦ q.pmf i - d i
  have ha (i) : 0 ≤ a i := sub_nonneg.mpr (min_le_left _ _)
  have hb (i) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have eq : (∑ i, a i) = ∑ i, b i := by
    simp only [a, b, Finset.sum_sub_distrib, p.sum_one, q.sum_one]
  let J := fun i j ↦ (if i = j then d i else 0) + a i * b j / (∑ k, a k)
  have row (i) : ∑ j, J i j = p.pmf i := by
    unfold J
    simp only [div_eq_mul_inv]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv]
    rw [← eq, normalize a ha i]
    have hd : (∑ j, if i = j then d i else 0) = d i := by simp
    rw [hd]
    unfold a
    ring
  have col (j) : ∑ i, J i j = q.pmf j := by
    unfold J
    simp only [div_eq_mul_inv]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [eq, mul_comm _ (b j), normalize b hb j]
    have hd : (∑ i, if i = j then d i else 0) = d j := by simp
    rw [hd]
    unfold b
    ring
  have diag (i) : J i i = d i := by
    rcases le_total (p.pmf i) (q.pmf i) with h | h
    · have hz : a i = 0 := sub_eq_zero.mpr (min_eq_left h).symm
      unfold J
      rw [hz, zero_mul, zero_div, add_zero]
      split
      · rfl
      · contradiction
    · have hz : b i = 0 := sub_eq_zero.mpr (min_eq_right h).symm
      unfold J
      rw [hz, mul_zero, zero_div, add_zero]
      split
      · rfl
      · contradiction
  refine ⟨J, ?_, row, col, diag, sub_eq_zero.mp ?_⟩
  · intro i j
    have hd : 0 ≤ d i := le_min (p.nonneg i) (q.nonneg i)
    have hi : 0 ≤ (if i = j then d i else 0) := by
      split
      · exact hd
      · exact le_rfl
    exact add_nonneg hi
      (div_nonneg (mul_nonneg (ha i) (hb j)) (Finset.sum_nonneg fun k _ ↦ ha k))
  · rw [gap p q J row col]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [diag]
    rcases le_total (p.pmf i) (q.pmf i) with h | h
    · rw [min_eq_left (sub_le_sub_right h _)]
      exact sub_eq_zero.mpr (min_eq_left h).symm
    · rw [min_eq_right (sub_le_sub_right h _)]
      exact sub_eq_zero.mpr (min_eq_right h).symm

end MathEconLibTest.CouplingCancellation
