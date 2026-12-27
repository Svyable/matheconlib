/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefCoupledFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact two-channel productivity threshold

Two individually subcritical feedback loops can interact. For a
nonnegative two-channel gain, the off-diagonal product must be strictly
below the product of the two unused diagonal margins. At equality, an
explicit positive vector is a fixed point, and the original larger
industry system is singular as well.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

/-- The positive-candidate output for unit surplus scaled by the determinant. -/
noncomputable def twoChannelPlan (B : Matrix Bool Bool ℝ) : Bool → ℝ :=
  fun i ↦ if i then 1 - B false false + B true false
    else 1 - B true true + B false true

/-- The joint feedback margin, unnormalized by either diagonal slack. -/
noncomputable def twoChannelMargin (B : Matrix Bool Bool ℝ) : ℝ :=
  (1 - B false false) * (1 - B true true) - B false true * B true false

theorem twoChannel_surplus (B : Matrix Bool Bool ℝ) :
    (1 - B) *ᵥ twoChannelPlan B = fun _ ↦ twoChannelMargin B := by
  funext i
  rw [sub_mulVec, one_mulVec]
  cases i <;> simp [twoChannelPlan, twoChannelMargin, mulVec, dotProduct] <;> ring

theorem twoChannel_plan_pos (B : Matrix Bool Bool ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (h0 : B false false < 1) (h1 : B true true < 1) :
    ∀ i, 0 < twoChannelPlan B i := by
  intro i
  cases i
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h1) (hb false true)
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h0) (hb true false)

/-- The exact two-channel condition: both individual diagonal margins
must be positive and their product must exceed cross feedback. -/
theorem twoChannel_productive_iff (B : Matrix Bool Bool ℝ) (hb : ∀ i j, 0 ≤ B i j) :
    Productive B ↔ B false false < 1 ∧ B true true < 1 ∧ 0 < twoChannelMargin B := by
  constructor
  · rintro ⟨w, hw, hs⟩
    have h0 : B false false * w false + B false true * w true < w false := by
      simpa [mulVec, dotProduct, add_comm] using hs false
    have h1 : B true false * w false + B true true * w true < w true := by
      simpa [mulVec, dotProduct, add_comm] using hs true
    have h0' : B false true * w true <
        (1 - B false false) * w false := by linarith
    have h1' : B true false * w false <
        (1 - B true true) * w true := by linarith
    have hp0 : 0 < (1 - B false false) * w false :=
      (mul_nonneg (hb false true) (hw true).le).trans_lt h0'
    have hp1 : 0 < (1 - B true true) * w true :=
      (mul_nonneg (hb true false) (hw false).le).trans_lt h1'
    have hd0 : B false false < 1 := sub_pos.mp
      (pos_of_mul_pos_left hp0 (hw false).le)
    have hd1 : B true true < 1 := sub_pos.mp
      (pos_of_mul_pos_left hp1 (hw true).le)
    refine ⟨hd0, hd1, sub_pos.mpr ?_⟩
    have hmul := (mul_le_mul_of_nonneg_right h0'.le
      (mul_nonneg (hb true false) (hw false).le)).trans_lt
      (mul_lt_mul_of_pos_left h1' hp0)
    by_contra! hbad
    have hle := mul_le_mul_of_nonneg_right hbad (mul_nonneg (hw false).le (hw true).le)
    have hlt : (B false true * B true false) * (w false * w true) <
        ((1 - B false false) * (1 - B true true)) * (w false * w true) := by
      convert hmul using 1 <;> ring
    exact (not_lt_of_ge hle) hlt
  · rintro ⟨h0, h1, hm⟩
    refine ⟨twoChannelPlan B, twoChannel_plan_pos B hb h0 h1, ?_⟩
    intro i
    have hi := congrFun (twoChannel_surplus B) i
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hi
    linarith

/-- At zero joint margin and positive individual margins the candidate is
a strictly positive fixed point. -/
theorem twoChannel_fixed_boundary (B : Matrix Bool Bool ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (h0 : B false false < 1) (h1 : B true true < 1)
    (hm : twoChannelMargin B = 0) :
    (∀ i, 0 < twoChannelPlan B i) ∧ B *ᵥ twoChannelPlan B = twoChannelPlan B := by
  refine ⟨twoChannel_plan_pos B hb h0 h1, ?_⟩
  have he := twoChannel_surplus B
  rw [hm, sub_mulVec, one_mulVec] at he
  exact (sub_eq_zero.mp he).symm

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- A nonzero fixed vector of the reduced feedback system lifts to a
nonzero null vector of the updated industry's balance matrix. -/
theorem feedback_singular_lift {K : Type*} [Fintype K]
    (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ) (z : K → ℝ) (hz : z ≠ 0)
    (he : feedbackGain A U V *ᵥ z = z) :
    ¬ IsUnit (1 - (A + U * V)) := by
  let x := (1 - A)⁻¹ *ᵥ (0 + U *ᵥ z)
  have hb : z = feedbackGain A U V *ᵥ z + V *ᵥ ((1 - A)⁻¹ *ᵥ 0) := by
    simpa only [mulVec_zero, add_zero] using he.symm
  have h := feedback_lift ha hp U V 0 z hb
  have hvx : V *ᵥ x = z := h.1
  have hx : x = (A + U * V) *ᵥ x := by simpa only [add_zero] using h.2
  have hnull : (1 - (A + U * V)) *ᵥ x = 0 := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact hx
  intro hunit
  have hx0 : x = 0 := (mulVec_injective_iff_isUnit.mpr hunit)
    (hnull.trans (mulVec_zero _).symm)
  apply hz
  rw [← hvx, hx0, mulVec_zero]

/-- The explicit joint tariff for two simultaneous channels, evaluated
on their actual VLU feedback matrix. -/
theorem coupled_two_channels_iff (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I Bool ℝ) (V : Matrix Bool I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i) :
    Productive (A + U * V) ↔
      let G := feedbackGain A U V
      G false false < 1 ∧ G true true < 1 ∧ 0 < twoChannelMargin G :=
  (feedback_productive_iff ha hp U V hu hv).trans
    (twoChannel_productive_iff _ (feedbackGain_nonneg ha hp U V hu hv))

/-- Boundary equality for the small gain is singularity of the larger
industry, not merely a failure of this sufficient certificate. -/
theorem coupled_two_channels_boundary (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I Bool ℝ) (V : Matrix Bool I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i)
    (h0 : feedbackGain A U V false false < 1)
    (h1 : feedbackGain A U V true true < 1)
    (hm : twoChannelMargin (feedbackGain A U V) = 0) :
    ¬ IsUnit (1 - (A + U * V)) := by
  let G := feedbackGain A U V
  obtain ⟨hw, hf⟩ := twoChannel_fixed_boundary G
    (feedbackGain_nonneg ha hp U V hu hv) h0 h1 hm
  apply feedback_singular_lift ha hp U V (twoChannelPlan G) _ hf
  intro hz
  have he := congrFun hz false
  exact (hw false).ne' he

/-- Diagonal margins alone falsely certify a gain with every entry one
half. Its two-channel margin is zero at the exact cliff. -/
theorem twoChannel_diagonals_false_safe :
    ∃ B : Matrix Bool Bool ℝ, (∀ i j, 0 ≤ B i j) ∧
      B false false < 1 ∧ B true true < 1 ∧ ¬ Productive B := by
  let B : Matrix Bool Bool ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hb : ∀ i j, 0 ≤ B i j := by intro i j; norm_num [B]
  refine ⟨B, hb, ?_, ?_, ?_⟩
  · norm_num [B]
  · norm_num [B]
  · rw [twoChannel_productive_iff B hb]
    norm_num [B, twoChannelMargin]

end MathEconLibExamples.Leontief
