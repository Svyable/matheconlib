/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Childcare subsidies and returns to extra earnings

A household keeps a fraction a of earnings and pays a fixed cost C. For policy
context see Urban Institute, Balancing at the Edge of the Cliff. These stylized
rules capture neither behavioral responses nor the fiscal cost of reform.
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.Decision.CareSubsidy

variable (a C S T : ℝ)

/-- Disposable income with eligibility through the cutoff T, inclusive. -/
def cliff (y : ℝ) : ℝ := a * y - C + if y ≤ T then S else 0

/-- An earnings increase loses money exactly when the lost subsidy exceeds the net raise. -/
theorem extra_shift_loss_iff (ha : 0 ≤ a) {x y : ℝ} (h : x < y) :
    cliff a C S T y < cliff a C S T x ↔ x ≤ T ∧ T < y ∧ a * (y - x) < S := by
  have hm := mul_le_mul_of_nonneg_left h.le ha
  unfold cliff
  by_cases hy : y ≤ T
  · rw [ite_eq_left hy, ite_eq_left (h.le.trans hy)]
    exact iff_of_false (by linarith) (fun e ↦ (not_lt_of_ge hy) e.2.1)
  rw [ite_eq_right hy]
  by_cases hx : x ≤ T
  · rw [ite_eq_left hx]
    exact ⟨fun e ↦ ⟨hx, lt_of_not_ge hy, by linarith⟩, fun e ↦ by linarith [e.2.2]⟩
  rw [ite_eq_right hx]
  exact iff_of_false (by linarith) (fun e ↦ hx e.1)

/-- A subsidy declining linearly from S to zero over width w above T. -/
def phaseout (w y : ℝ) : ℝ :=
  a * y - C + S * max 0 (1 - max 0 (y - T) / w)

private theorem positive_part (x y : ℝ) (h : x ≤ y) :
    max 0 y - max 0 x ≤ y - x := by
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (0 : ℝ) x]) (by linarith [le_max_right (0 : ℝ) x])

/-- The smallest monotone taper satisfies a times width equal to the subsidy. -/
theorem phaseout_monotoneOn_iff (hS : 0 ≤ S) (hT : 0 ≤ T) {w : ℝ} (hw : 0 < w) :
    MonotoneOn (phaseout a C S T w) (Set.Ici 0) ↔ S ≤ a * w := by
  constructor
  · intro h
    have he := h (show T ∈ Set.Ici (0 : ℝ) from hT)
      (show T + w ∈ Set.Ici (0 : ℝ) from add_nonneg hT hw.le) (by linarith)
    simp only [phaseout, sub_self, max_self, zero_div, sub_zero, max_eq_right zero_le_one,
      mul_one, add_sub_cancel_left, max_eq_right hw.le, div_self hw.ne', mul_zero] at he
    linarith
  · intro h x _ y _ hxy
    have hm := div_le_div_of_nonneg_right (show max 0 (x - T) ≤ max 0 (y - T) from
      max_le_max le_rfl (by linarith)) hw.le
    have h₁ := positive_part (x - T) (y - T) (by linarith)
    have h₂ := positive_part (1 - max 0 (y - T) / w) (1 - max 0 (x - T) / w)
      (by linarith)
    have h₃ : max 0 (1 - max 0 (x - T) / w) - max 0 (1 - max 0 (y - T) / w) ≤
        (y - x) / w := by
      have hd := div_le_div_of_nonneg_right h₁ hw.le
      rw [sub_div, show y - T - (x - T) = y - x by ring] at hd
      linarith
    have h₄ : S * ((y - x) / w) ≤ a * (y - x) := by
      rw [← mul_div_assoc, div_le_iff₀ hw]
      linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy)]
    unfold phaseout
    linarith [mul_le_mul_of_nonneg_left h₃ hS]

end MathEconLibExamples.Decision.CareSubsidy
