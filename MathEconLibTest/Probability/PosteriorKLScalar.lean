/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Research candidate only; no dependency on new KL API.
The mathematical proof and AI assistance are documented in research/posterior-kl/README.md. -/

open scoped BigOperators

namespace PosteriorKL

/-- Logarithm lies above the chord joining 1 and t. -/
theorem log_chord {t r : ℝ} (ht : 1 < t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    (Real.log t / (t - 1)) * (r - 1) ≤ Real.log r := by
  have hden : 0 < t - 1 := sub_pos.mpr ht
  let w := (r - 1) / (t - 1)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hr) hden.le
  have hw1 : w ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hpoint : (1 - w) * 1 + w * t = r := by
    dsimp [w]
    field_simp [ne_of_gt hden] <;> ring
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by exact Set.mem_Ioi.mpr (by norm_num))
    (show t ∈ Set.Ioi 0 by exact Set.mem_Ioi.mpr (lt_trans zero_lt_one ht))
    (sub_nonneg.mpr hw1) hw0 (by ring : (1 - w) + w = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hpoint] at hc
  calc
    (Real.log t / (t - 1)) * (r - 1) = w * Real.log t := by
      dsimp [w]
      ring
    _ ≤ Real.log r := hc

/-- A one-dimensional envelope lemma, equality at m=1/b. -/
theorem scalar_envelope {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Real.log m - b * (m - 1) ≤ b - 1 - Real.log b := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hb hm)
  rw [Real.log_mul (ne_of_gt hb) (ne_of_gt hm)] at h
  linarith

/-- Scalar reverse-Jensen form of the sharp KL budget. -/
theorem reverseJensen {ι : Type*} [Fintype ι] (p r : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {t : ℝ} (ht : 1 < t) (hr : ∀ i, 1 ≤ r i) (hrt : ∀ i, r i ≤ t) :
    let b := Real.log t / (t - 1)
    let m := ∑ i, p i * r i
    Real.log m - (∑ i, p i * Real.log (r i)) ≤ b - 1 - Real.log b := by
  classical
  dsimp
  let b := Real.log t / (t - 1)
  let m := ∑ i, p i * r i
  have hb : 0 < b := div_pos (Real.log_pos ht) (sub_pos.mpr ht)
  have hm : 1 ≤ m := by
    calc
      1 = ∑ i, p i := hp1.symm
      _ ≤ ∑ i, p i * r i := Finset.sum_le_sum (fun i _ => by
        nlinarith [mul_nonneg (hp i) (sub_nonneg.mpr (hr i))])
  have hJ : b * (m - 1) ≤ ∑ i, p i * Real.log (r i) := by
    calc
      b * (m - 1) = b * (∑ i, p i * (r i - 1)) := by
        congr 1
        dsimp [m]
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, hp1]
      _ = ∑ i, p i * (b * (r i - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ ≤ ∑ i, p i * Real.log (r i) := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (log_chord ht (hr i) (hrt i)) (hp i))
  calc
    _ ≤ Real.log m - b * (m - 1) := sub_le_sub_left hJ _
    _ ≤ _ := scalar_envelope hb (zero_lt_one.trans_le hm)

end PosteriorKL

#print axioms PosteriorKL.log_chord
#print axioms PosteriorKL.scalar_envelope
#print axioms PosteriorKL.reverseJensen
