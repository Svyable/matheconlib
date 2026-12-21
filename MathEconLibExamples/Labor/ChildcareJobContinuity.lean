/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The value of backup childcare when outages can cost a job

An employed household earns `y` per period, loses `L` on an uncovered
outage, and may leave employment permanently after such an outage.
The outside value is zero. A backup contract charges `f` while employed.
The household is risk neutral, the discount is below one, and the per-period
joint law is stationary conditional on continued employment. We compare two
commitments: always retain backup or never retain it.

Write `p` for primary outage probability, `m` for the probability of a
primary outage that would cost the job if uncovered, `r` for the probability
backup rescues a primary outage, and `t` for the probability it rescues
a job-threatening outage. The same joint law governs both commitments.
-/

@[expose] public section

namespace MathEconLibExamples.Labor.ChildcareJobContinuity

/-- The employed value for per-period expected reward `g` and exit probability `d`. -/
noncomputable def contractValue (β g d : ℝ) : ℝ :=
  g / (1 - β + β * d)

/-- All four cells inside the primary-outage event are feasible exactly on the stated interval. -/
theorem rescuedThreat_feasible_iff (p r m t : ℝ) :
    (0 ≤ t ∧ 0 ≤ r - t ∧ 0 ≤ m - t ∧ 0 ≤ p - r - m + t) ↔
      max 0 (r + m - p) ≤ t ∧ t ≤ min r m := by
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨⟨h₀, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₀, h₃⟩, h₁, h₂⟩
    exact ⟨h₀, by linarith, by linarith, by linarith⟩

/-- Backup is worthwhile exactly up to recovered current loss plus protected continuation. -/
theorem backupValue_ge_iff_fee_le (β y L p m r t f : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hm : 0 ≤ m) (ht : t ≤ m) :
    contractValue β (y - L * p) m ≤ contractValue β (y - L * (p - r) - f) (m - t) ↔
      f ≤ L * r + β * contractValue β (y - L * p) m * t := by
  have hd₀ : 0 < 1 - β + β * m := by
    linarith [mul_nonneg hβ₀ hm]
  have hd₁ : 0 < 1 - β + β * (m - t) := by
    linarith [mul_nonneg hβ₀ (sub_nonneg.mpr ht)]
  let V₀ := contractValue β (y - L * p) m
  let V₁ := contractValue β (y - L * (p - r) - f) (m - t)
  change V₀ ≤ V₁ ↔ f ≤ L * r + β * V₀ * t
  have h₀ : (1 - β + β * m) * V₀ = y - L * p := by
    rw [mul_comm]
    exact (eq_div_iff (ne_of_gt hd₀)).mp rfl
  have h₁ : (1 - β + β * (m - t)) * V₁ = y - L * (p - r) - f := by
    rw [mul_comm]
    exact (eq_div_iff (ne_of_gt hd₁)).mp rfl
  have gap : (1 - β + β * (m - t)) * (V₁ - V₀) = L * r + β * V₀ * t - f := by
    calc
      _ = (1 - β + β * (m - t)) * V₁ - (1 - β + β * m) * V₀ + β * V₀ * t := by ring
      _ = _ := by rw [h₀, h₁]; ring
  constructor
  · intro h
    have hg := mul_nonneg hd₁.le (sub_nonneg.mpr h)
    rw [gap] at hg
    exact sub_nonneg.mp hg
  · intro h
    by_contra! hf
    have hg := mul_neg_of_pos_of_neg hd₁ (sub_neg.mpr hf)
    rw [gap] at hg
    exact (not_lt_of_ge (sub_nonneg.mpr h)) hg

private theorem illustration_fee (t f : ℝ) (ht : t ≤ 5 / 100) :
    contractValue (9 / 10) 180 (5 / 100) ≤
      contractValue (9 / 10) (192 - f) (5 / 100 - t) ↔ f ≤ 12 + (32400 / 29) * t := by
  have h := backupValue_ge_iff_fee_le (9 / 10) 200 200 (10 / 100) (5 / 100)
    (6 / 100) t f (by norm_num) (by norm_num) (by norm_num) ht
  norm_num [contractValue] at h ⊢
  convert h using 1 <;> ring_nf

/-- The low-value law gives one job-threatening rescue per hundred periods. -/
theorem lowLaw_fee (f : ℝ) :
    contractValue (9 / 10) 180 (5 / 100) ≤ contractValue (9 / 10) (192 - f) (4 / 100) ↔
      f ≤ 672 / 29 := by
  convert illustration_fee (1 / 100) f (by norm_num) using 1 <;> norm_num

/-- The high-value law rescues every job-threatening outage. -/
theorem highLaw_fee (f : ℝ) :
    contractValue (9 / 10) 180 (5 / 100) ≤ contractValue (9 / 10) (192 - f) 0 ↔
      f ≤ 1968 / 29 := by
  convert illustration_fee (5 / 100) f (by norm_num) using 1 <;> norm_num

/-- These two conditional overlap choices realize the same primary, rescue, and threat totals. -/
theorem example_sharp_cells :
    (max (0 : ℝ) (6 / 100 + 5 / 100 - 10 / 100) = 1 / 100) ∧
      (min (6 / 100 : ℝ) (5 / 100) = 5 / 100) := by
  norm_num [max_def, min_def]

/-- Without knowing which outages threaten employment, this is the exact robust fee. -/
theorem example_robust_fee (f : ℝ) :
    (∀ t : ℝ, 1 / 100 ≤ t → t ≤ 5 / 100 →
      contractValue (9 / 10) 180 (5 / 100) ≤
        contractValue (9 / 10) (192 - f) (5 / 100 - t)) ↔ f ≤ 672 / 29 := by
  constructor
  · intro h
    have ht := h (1 / 100) le_rfl (by norm_num)
    have hd : (5 / 100 : ℝ) - 1 / 100 = 4 / 100 := by norm_num
    rw [hd] at ht
    exact (lowLaw_fee f).mp ht
  · intro hf t hlow hhigh
    apply (illustration_fee t f hhigh).mpr
    have h₁ := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 32400 / 29 by norm_num)
    linarith only [hf, h₁]

end MathEconLibExamples.Labor.ChildcareJobContinuity
