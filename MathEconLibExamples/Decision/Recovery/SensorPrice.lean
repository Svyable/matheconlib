/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.FeatureChoice

/-!
# Sensitivity of the reduced two-sensor game

X costs c, Y costs zero. Before prices the loss vectors are (0,3) and
(1,0). These formulas apply to the two undominated policies. The separate
ticket proof checks the full eight-plan menu at c = 1/4.
-/

@[expose] public section
namespace Recovery.SensorPrice
open FeatureChoice

noncomputable def cost (c x p : ℝ) := x * (c + 3 * (1-p)) + (1-x) * p

noncomputable def regret (c x p : ℝ) := cost c x p - min (c + 3 * (1-p)) p

/-- The welfare equalizer is independent of price in the interior. -/
theorem welfare {c : ℝ} (hc : 0 ≤ c) (ht : c < 1) (x : ℝ) :
    (∀ p : ℝ, 1/2 ≤ p → p ≤ 1 → cost c x p ≤ (3+c)/4) ↔ x = 1/4 := by
  constructor
  · intro h
    have h₁ := h 1 (by norm_num) le_rfl
    have h₂ := h (1/2) le_rfl (by norm_num)
    unfold cost at h₁ h₂
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ (show 0 < c+1 by linarith)
      linarith
    · apply le_of_mul_le_mul_left _ (show 0 < 1-c by linarith)
      linarith
  · rintro rfl p _ _
    unfold cost
    exact le_of_eq (by ring)

theorem equalizer (c x : ℝ) : cost c x ((3+c)/4) = (3+c)/4 := by
  unfold cost
  ring

/-- Charging for X changes the regret-minimizing mix. -/
theorem revision {c : ℝ} (hc : 0 ≤ c) (ht : c < 1) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    (∀ p : ℝ, 1/2 ≤ p → p ≤ 1 → regret c x p ≤ (1-c*c)/2) ↔ x = (1-c)/2 := by
  have hu : 0 < 1+c := by linarith
  have hv : 0 < 1-c := by linarith
  have h := unique_mix hu hv x
  rw [show 1+c+(1-c) = 2 by ring, show (1+c)*(1-c) = 1-c*c by ring] at h
  rw [← h, risk, max_le_iff]
  have sub_min_eq_max (a b d : ℝ) : a - min b d = max (a-b) (a-d) := by
    rcases le_total b d with h | h
    · rw [min_eq_left h, max_eq_left (sub_le_sub_left h _)]
    · rw [min_eq_right h, max_eq_right (sub_le_sub_left h _)]
  simp only [regret, cost, sub_min_eq_max, max_le_iff]
  constructor
  · intro hle
    exact ⟨by linarith [(hle (1/2) le_rfl (by norm_num)).2],
      by linarith [(hle 1 (by norm_num) le_rfl).1]⟩
  · rintro ⟨hl, hr⟩ p hp hq
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hq)]
    · linarith [mul_nonneg hx (sub_nonneg.mpr hp)]

end Recovery.SensorPrice
