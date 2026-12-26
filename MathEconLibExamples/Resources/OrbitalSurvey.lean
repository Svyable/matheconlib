/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.OrbitalSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Surveying an orbital resource before committing to production

Only the local processing cost is uncertain. A risk-neutral buyer must choose both
entry and output before learning that cost, unless it buys a two-report survey.
The two costs can be conditional means. Freight, capacity and demand stay fixed.
The survey fee is paid once, before either report.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.OrbitalSupply

variable (s : Plant) (p : ℝ)

/-- Savings relative to imports at output x when the local unit cost is c. -/
def gain (c x : ℝ) : ℝ :=
  imports { s with localUnit := c } p - opened { s with localUnit := c } p x

/-- Feasible savings include declining to build, which saves zero. -/
def attainable (c y : ℝ) : Prop :=
  y = 0 ∨ ∃ x, 0 ≤ x ∧ x ≤ limit s ∧ y = gain s p c x

/-- Best savings from choosing between imports and full useful output. -/
def best (c : ℝ) : ℝ := max 0 (gain s p c (limit s))

/-- These two plans suffice even when all intermediate outputs are available. -/
theorem best_optimal (c : ℝ) (hq : 0 ≤ limit s) (hf : 0 ≤ s.setup + p * s.equipmentMass) :
    attainable s p c (best s p c) ∧ ∀ y, attainable s p c y → y ≤ best s p c := by
  constructor
  · rcases le_total 0 (gain s p c (limit s)) with h | h
    · exact Or.inr ⟨limit s, hq, le_rfl, max_eq_right h⟩
    · exact Or.inl (max_eq_left h)
  · rintro y (rfl | ⟨x, hx, hcap, rfl⟩)
    · exact le_max_left _ _
    unfold best gain
    rw [savings, savings]
    dsimp
    rcases le_total 0 (s.earthUnit + p * s.shippedMass - c) with h | h
    · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right hcap h])
    · exact le_max_of_le_left (sub_nonpos.mpr
        ((mul_nonpos_of_nonneg_of_nonpos hx h).trans hf))

/-- A fixed output chosen without the survey earns exactly its mean-cost savings. -/
theorem pooled_gain (q a b x : ℝ) :
    gain s p (q * a + (1 - q) * b) x =
      q * gain s p a x + (1 - q) * gain s p b x := by
  unfold gain opened imports
  dsimp
  ring

/-- Maximum fee for the survey, in the same units as the import bill. -/
def surveyValue (q a b : ℝ) : ℝ :=
  q * best s p a + (1 - q) * best s p b - best s p (q * a + (1 - q) * b)

/-- When the reports weakly favor opposite decisions, the fee ceiling is the
smaller of the two expected mistakes made by committing in advance. -/
theorem surveyValue_eq_min (q a b : ℝ) (ha : 0 ≤ gain s p a (limit s))
    (hb : gain s p b (limit s) ≤ 0) :
    surveyValue s p q a b =
      min (q * gain s p a (limit s)) ((1 - q) * (-gain s p b (limit s))) := by
  unfold surveyValue best
  rw [max_eq_right ha, max_eq_left hb, pooled_gain]
  rcases le_total 0 (q * gain s p a (limit s) + (1 - q) * gain s p b (limit s)) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- A fee is strictly worthwhile exactly when it beats both expected mistakes.
This test still works for tied decisions and zero-probability reports. -/
theorem survey_pays_iff (q a b fee : ℝ) (ha : 0 ≤ gain s p a (limit s))
    (hb : gain s p b (limit s) ≤ 0) :
    fee < surveyValue s p q a b ↔
      fee < q * gain s p a (limit s) ∧ fee < (1 - q) * (-gain s p b (limit s)) := by
  rw [surveyValue_eq_min s p q a b ha hb, lt_min_iff]

/-- If both reports admit the same optimal decision, information is worthless. -/
theorem surveyValue_eq_zero (q a b : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : (0 ≤ gain s p a (limit s) ∧ 0 ≤ gain s p b (limit s)) ∨
      (gain s p a (limit s) ≤ 0 ∧ gain s p b (limit s) ≤ 0)) :
    surveyValue s p q a b = 0 := by
  unfold surveyValue best
  rw [pooled_gain]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [max_eq_right ha, max_eq_right hb, max_eq_right
      (add_nonneg (mul_nonneg hq ha) (mul_nonneg (sub_nonneg.mpr hq') hb)), sub_self]
  · rw [max_eq_left ha, max_eq_left hb, max_eq_left
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hq ha)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq') hb))]
    ring

/-- With strictly opposed reports, the survey is uniquely most valuable at the
prior where the buyer is indifferent about building without information. -/
theorem survey_peak (q r a b : ℝ) (ha : 0 < gain s p a (limit s))
    (hb : gain s p b (limit s) < 0)
    (hr : gain s p (r * a + (1 - r) * b) (limit s) = 0) (hne : q ≠ r) :
    surveyValue s p q a b < surveyValue s p r a b := by
  rw [pooled_gain] at hr
  rw [surveyValue_eq_min s p q a b ha.le hb.le, surveyValue_eq_min s p r a b ha.le hb.le,
    min_eq_left (by linarith : r * gain s p a (limit s) ≤ (1 - r) * (-gain s p b (limit s)))]
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_of_le_of_lt (min_le_left _ _) (mul_lt_mul_of_pos_right h ha)
  · apply lt_of_le_of_lt (min_le_right _ _)
    linarith [mul_lt_mul_of_neg_right h hb]

/-- At freight four, the mineral plant earns four or loses eight. The survey
is worth most when the good report has probability two thirds. -/
theorem mineral_survey (q : ℝ) :
    surveyValue ⟨10, 6, 6, 2, 1, 1, 2⟩ 4 q 2 4 ≤ 8 / 3 ∧
      (surveyValue ⟨10, 6, 6, 2, 1, 1, 2⟩ 4 q 2 4 = 8 / 3 ↔ q = 2 / 3) := by
  rw [surveyValue_eq_min _ _ _ _ _ (by norm_num [gain, imports, opened, limit])
    (by norm_num [gain, imports, opened, limit])]
  norm_num [gain, imports, opened, limit, -min_le_iff]
  rcases le_total (q * 4) ((1 - q) * 8) with h | h
  · rw [min_eq_left h]
    constructor
    · linarith
    · constructor <;> intro he <;> linarith
  · rw [min_eq_right h]
    constructor
    · linarith
    · constructor <;> intro he <;> linarith

end MathEconLibExamples.OrbitalSupply
