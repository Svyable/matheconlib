/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.MixtureOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality in finite mixture contraction

For two specified input laws the sharp bound is attained exactly when one output
event separates every surplus row from every deficit row by the full coefficient.
The proof sums the nonnegative slack of this event over all active pairs. It also
covers equal input laws and constant channels. No normalization by a possibly
zero total variation distance is needed.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {S T : Type*} [Fintype S] [Fintype T]

private theorem event_bound (p q : FinDist T) (A : Finset T) :
    2 * ((∑ t ∈ A, p.pmf t) - ∑ t ∈ A, q.pmf t) ≤ ∑ t, |p.pmf t - q.pmf t| := by
  classical
  let w := fun t => p.pmf t - q.pmf t
  have hz : ∑ t, w t = 0 := by simp only [w, Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have h : (∑ t, (2 * (if t ∈ A then w t else 0) - w t)) ≤ ∑ t, |w t| := by
    refine Finset.sum_le_sum fun t _ => ?_
    split
    · linarith [le_abs_self (w t)]
    · linarith [neg_le_abs (w t)]
  rw [Finset.sum_sub_distrib, hz, sub_zero, ← Finset.mul_sum, ← Finset.sum_filter] at h
  simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter, w, Finset.sum_sub_distrib] using h

private theorem event_attains (p q : FinDist T) :
    ∃ A : Finset T, 2 * ((∑ t ∈ A, p.pmf t) - ∑ t ∈ A, q.pmf t) =
      ∑ t, |p.pmf t - q.pmf t| := by
  classical
  let w := fun t => p.pmf t - q.pmf t
  refine ⟨Finset.univ.filter fun t => 0 ≤ w t, ?_⟩
  have hz : ∑ t, w t = 0 := by simp only [w, Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  change (∑ t, 2 * (if 0 ≤ w t then w t else 0)) = ∑ t, |w t|
  conv_lhs =>
    rw [← sub_zero (∑ t, _)]
    rhs
    rw [← hz]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  · rename_i h
    rw [abs_of_nonneg h]
    ring
  · rename_i h
    rw [abs_of_nonpos (le_of_not_ge h)]
    ring

private theorem weighted_eq_iff (w x : S → ℝ) (c : ℝ) (hz : ∑ i, w i = 0)
    (hc : ∀ i j, x i - x j ≤ c) :
    2 * (∑ i, w i * x i) = c * ∑ i, |w i| ↔
      ∀ i j, 0 < w i → w j < 0 → x i - x j = c := by
  let f := fun i => |w i| + w i
  let g := fun j => |w j| - w j
  let m := ∑ i, |w i|
  have hf (i) : 0 ≤ f i := by unfold f; linarith [neg_le_abs (w i)]
  have hg (j) : 0 ≤ g j := sub_nonneg.mpr (le_abs_self _)
  have hF : ∑ i, f i = m := by simp only [f, Finset.sum_add_distrib, hz, add_zero, m]
  have hG : ∑ j, g j = m := by simp only [g, Finset.sum_sub_distrib, hz, sub_zero, m]
  let d := fun i j => f i * g j * (c - (x i - x j))
  have hd (i j) : 0 ≤ d i j := mul_nonneg (mul_nonneg (hf i) (hg j)) (sub_nonneg.mpr (hc i j))
  have hs : (∑ i, ∑ j, d i j) = m * (c * m - 2 * ∑ i, w i * x i) := by
    calc
      _ = ∑ i, (f i * (c - x i) * m + f i * ∑ j, g j * x j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold d; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hF]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hF]
        simp only [f, g, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
  constructor
  · intro he i j hi hj
    have z : (∑ i, ∑ j, d i j) = 0 := by rw [hs, he]; simp [m]
    have zi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hd i j)).1 z i (Finset.mem_univ i)
    have zij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hd i j)).1 zi j (Finset.mem_univ j)
    have fi : 0 < f i := add_pos_of_nonneg_of_pos (abs_nonneg _) hi
    have gj : 0 < g j := sub_pos.mpr (hj.trans_le (abs_nonneg _))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zij).resolve_left (mul_pos fi gj).ne')).symm
  · intro he
    have z : (∑ i, ∑ j, d i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : 0 < w i
      · by_cases hj : w j < 0
        · simp [d, he i j hi hj]
        · simp [d, g, abs_of_nonneg (le_of_not_gt hj)]
      · simp [d, f, abs_of_nonpos (le_of_not_gt hi)]
    rw [hs] at z
    rcases mul_eq_zero.mp z with hm | h
    · have hw (i) : w i = 0 := abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).1 hm i
          (Finset.mem_univ i))
      simp [hw]
    · exact (sub_eq_zero.mp h).symm

/-- A single output event must realize the full row gap on every active pair.
For equal input laws this condition is vacuous. -/
theorem sum_abs_finMixture_sub_eq_iff [Nonempty S] (μ ν : FinDist S) (P : S → FinDist T) :
    (∑ t, |(finMixture μ P).pmf t - (finMixture ν P).pmf t|) =
        dobrushin P * ∑ i, |μ.pmf i - ν.pmf i| ↔
      ∃ A : Finset T, ∀ i j, ν.pmf i < μ.pmf i → μ.pmf j < ν.pmf j →
        (∑ t ∈ A, (P i).pmf t) - (∑ t ∈ A, (P j).pmf t) = dobrushin P := by
  let w := fun i => μ.pmf i - ν.pmf i
  let x := fun (A : Finset T) i => ∑ t ∈ A, (P i).pmf t
  have hz : ∑ i, w i = 0 := by simp only [w, Finset.sum_sub_distrib, μ.sum_one, ν.sum_one, sub_self]
  have hl := (isLeast_finMixture_lipschitz_rowDiameter P).1
  have hb := (sum_abs_finMixture_sub_le_iff_row_pair_bound P hl.1).1 hl.2
  have hc (A) (i j) : x A i - x A j ≤ dobrushin P :=
    le_of_mul_le_mul_left ((event_bound (P i) (P j) A).trans (hb i j)) (by norm_num)
  have hm (A : Finset T) :
      (∑ t ∈ A, (finMixture μ P).pmf t) - (∑ t ∈ A, (finMixture ν P).pmf t) =
        ∑ i, w i * x A i := by
    simp only [finMixture_pmf, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [Finset.sum_comm]
    simp only [w, x, Finset.mul_sum]
  constructor
  · intro h
    obtain ⟨A, ha⟩ := event_attains (finMixture μ P) (finMixture ν P)
    rw [hm, h] at ha
    exact ⟨A, fun i j hi hj => (weighted_eq_iff w (x A) _ hz (hc A)).1 ha i j
      (sub_pos.mpr hi) (sub_neg.mpr hj)⟩
  · rintro ⟨A, ha⟩
    have h := event_bound (finMixture μ P) (finMixture ν P) A
    rw [hm, (weighted_eq_iff w (x A) _ hz (hc A)).2
      (fun i j hi hj => ha i j (sub_pos.mp hi) (sub_neg.mp hj))] at h
    exact le_antisymm (hl.2 μ ν) h

end MathEconLib.Probability.FinDist
