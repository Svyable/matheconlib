/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Decision.ProportionalGains
import Mathlib.Tactic.NormNum

/-! Regression tests for the derivative-free proportional-gain result. -/

namespace MathEconLibTest.Decision

open MathEconLib.Decision

example {u : ℝ → ℝ} (hu : ConvexOn ℝ Set.univ (fun t => u (Real.exp t)))
    {c₁ c₂ r : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hr : 1 ≤ r) :
    u (r * c₁) - u c₁ ≤ u (r * c₂) - u c₂ :=
  proportionalGain_mono_of_convexOn_logConsumption hu hc₁ hc hr

-- Log utility yields equality at every two positive initial levels.
example {c₁ c₂ r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : 0 < r) :
    Real.log (r * c₁) - Real.log c₁ = Real.log (r * c₂) - Real.log c₂ := by
  rw [Real.log_mul hr.ne' hc₁.ne', Real.log_mul hr.ne' hc₂.ne']
  simp

-- The monotone-gain conclusion fails for u(c) = -1/c, for example when doubling.
example :
    (fun c : ℝ => -(1 / c)) (2 * 2) - (fun c : ℝ => -(1 / c)) 2 <
      (fun c : ℝ => -(1 / c)) (2 * 1) - (fun c : ℝ => -(1 / c)) 1 := by
  norm_num

end MathEconLibTest.Decision
