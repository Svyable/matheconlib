/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-!
# Compatibility pins for Solow steady states

Compile-time checks of the public statements of `MathEconLibExamples.Macroeconomics.Solow`,
reached through the examples umbrella. Each pin fixes a declaration's type, so an accidental
change to a hypothesis or conclusion fails the build. The final checks apply the theorems to
concrete parameters: zero capital, zero saving, two positive steady states, and the Golden Rule.
This module contains only `example`s and belongs to `MathEconLibTest`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open Function MathEconLib.Examples.Macroeconomics.Solow

namespace SolowCompatibility

/-! ### The general capital update -/

section General

variable {f : ℝ → ℝ} {Γ s δ k : ℝ}

example : capitalStep f Γ s δ k = ((1 - δ) * k + s * f k) / Γ := rfl

example : consumption f s k = (1 - s) * f k := rfl

example (hΓ : 0 < Γ) (hs : 0 ≤ s) (hδ : δ ≤ 1) (hk : 0 ≤ k) (hf : 0 ≤ f k) :
    0 ≤ capitalStep f Γ s δ k :=
  capitalStep_nonneg hΓ hs hδ hk hf

example (hf : f 0 = 0) : IsFixedPt (capitalStep f Γ s δ) 0 :=
  isFixedPt_capitalStep_zero hf

example (hΓ : Γ ≠ 0) : IsFixedPt (capitalStep f Γ s δ) k ↔ s * f k = (Γ - 1 + δ) * k :=
  isFixedPt_capitalStep_iff hΓ

example (hΓ : Γ ≠ 0) (h : IsFixedPt (capitalStep f Γ s δ) k) :
    consumption f s k = f k - (Γ - 1 + δ) * k :=
  consumption_eq_of_isFixedPt hΓ h

example {kG : ℝ} {S : Set ℝ} (hΓ : Γ ≠ 0)
    (hG : IsMaxOn (fun k ↦ f k - (Γ - 1 + δ) * k) S kG) (hk : k ∈ S)
    (h : IsFixedPt (capitalStep f Γ s δ) k) :
    consumption f s k ≤ f kG - (Γ - 1 + δ) * kG :=
  consumption_le_of_isFixedPt_of_isMaxOn hΓ hG hk h

end General

/-! ### The square-root instance -/

section Sqrt

variable {s δ k : ℝ}

example : sqrtSteadyState s δ = (s / δ) ^ 2 := rfl

example (hs : 0 ≤ s) (hδ : 0 < δ) (hk : 0 ≤ k) :
    IsFixedPt (capitalStep Real.sqrt 1 s δ) k ↔ k = 0 ∨ k = sqrtSteadyState s δ :=
  isFixedPt_sqrt_iff hs hδ hk

example (hs : 0 ≤ s) (hδ : 0 < δ) :
    consumption Real.sqrt s (sqrtSteadyState s δ) = s * (1 - s) / δ :=
  consumption_sqrtSteadyState hs hδ

example (hδ : 0 < δ) : StrictMonoOn (fun s ↦ sqrtSteadyState s δ) (Set.Ici 0) :=
  sqrtSteadyState_strictMonoOn hδ

example (hs : 0 ≤ s) (hδ : 0 < δ) :
    consumption Real.sqrt s (sqrtSteadyState s δ) ≤
      consumption Real.sqrt (1 / 2) (sqrtSteadyState (1 / 2) δ) :=
  consumption_sqrtSteadyState_le hs hδ

example (hs : 0 ≤ s) (hδ : 0 < δ) :
    consumption Real.sqrt s (sqrtSteadyState s δ) =
        consumption Real.sqrt (1 / 2) (sqrtSteadyState (1 / 2) δ) ↔ s = 1 / 2 :=
  consumption_sqrtSteadyState_eq_iff hs hδ

end Sqrt

/-! ### Checked applications -/

/-- Zero capital is a steady state even with a positive saving rate. -/
example : IsFixedPt (capitalStep Real.sqrt 1 (1 / 2) (1 / 2)) 0 :=
  isFixedPt_capitalStep_zero Real.sqrt_zero

/-- With zero saving, zero is the only nonnegative steady state. -/
example {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) :
    IsFixedPt (capitalStep Real.sqrt 1 0 δ) k ↔ k = 0 := by
  rw [isFixedPt_sqrt_iff le_rfl hδ hk, sqrtSteadyState, zero_div, zero_pow two_ne_zero, or_self]

/-- With `s = δ = 1 / 2`, capital `1` is a steady state with consumption `1 / 2`. -/
example : IsFixedPt (capitalStep Real.sqrt 1 (1 / 2) (1 / 2)) 1 ∧
    consumption Real.sqrt (1 / 2) 1 = 1 / 2 := by
  have h1 : (1 : ℝ) = sqrtSteadyState (1 / 2) (1 / 2) := by norm_num [sqrtSteadyState]
  refine ⟨(isFixedPt_sqrt_iff (by norm_num) (by norm_num) zero_le_one).2 (Or.inr h1), ?_⟩
  have hc : consumption Real.sqrt (1 / 2) (sqrtSteadyState (1 / 2) (1 / 2)) = 1 / 2 := by
    rw [consumption_sqrtSteadyState (by norm_num) (by norm_num)]
    norm_num
  rwa [← h1] at hc

/-- With `s = 3 / 4` and `δ = 1 / 2`, capital `9 / 4` is a steady state with consumption `3 / 8`,
below the Golden Rule level `1 / 2`. -/
example : IsFixedPt (capitalStep Real.sqrt 1 (3 / 4) (1 / 2)) (9 / 4) ∧
    consumption Real.sqrt (3 / 4) (9 / 4) = 3 / 8 ∧
    consumption Real.sqrt (3 / 4) (9 / 4) <
      consumption Real.sqrt (1 / 2) (sqrtSteadyState (1 / 2) (1 / 2)) := by
  have h : (9 / 4 : ℝ) = sqrtSteadyState (3 / 4) (1 / 2) := by norm_num [sqrtSteadyState]
  refine ⟨(isFixedPt_sqrt_iff (by norm_num) (by norm_num) (by norm_num)).2 (Or.inr h), ?_, ?_⟩
  · rw [h, consumption_sqrtSteadyState (by norm_num) (by norm_num)]
    norm_num
  · rw [h]
    refine lt_of_le_of_ne (consumption_sqrtSteadyState_le (by norm_num) (by norm_num)) ?_
    rw [Ne, consumption_sqrtSteadyState_eq_iff (by norm_num) (by norm_num)]
    norm_num

end SolowCompatibility
