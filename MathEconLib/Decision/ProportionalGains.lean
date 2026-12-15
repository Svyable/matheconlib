/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proportional consumption gains

Convexity of utility in log consumption implies that the utility gain from a fixed proportional
increase is nondecreasing in initial consumption. The argument compares two complementary
convex combinations of the same endpoints. It does not require derivatives or monotone utility.
-/

@[expose] public section

namespace MathEconLib.Decision

private theorem convex_add_gain {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {x y t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) :
    g (x + t) - g x ≤ g (y + t) - g y := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  let D := y + t - x
  have hD : 0 < D := by dsimp [D]; linarith
  let a := (y - x) / D
  let b := t / D
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy) hD.le
  have hb : 0 ≤ b := div_nonneg h.le hD.le
  have hab : a + b = 1 := by
    dsimp [a, b, D] at *
    field_simp
    ring
  have hx : a * x + b * (y + t) = x + t := by
    dsimp [a, b, D] at *
    field_simp
    ring
  have hy : b * x + a * (y + t) = y := by
    dsimp [a, b, D] at *
    field_simp
    ring
  have h₁ := hg.2 (Set.mem_univ x) (Set.mem_univ (y + t)) ha hb hab
  have h₂ := hg.2 (Set.mem_univ x) (Set.mem_univ (y + t)) hb ha
    (by rw [add_comm, hab])
  simp only [smul_eq_mul, hx] at h₁
  simp only [smul_eq_mul, hy] at h₂
  calc
    g (x + t) - g x ≤
        (a * g x + b * g (y + t) + (b * g x + a * g (y + t))) - g x - g y := by
      linarith only [h₁, h₂]
    _ = g (y + t) - g y := by
      rw [show a * g x + b * g (y + t) + (b * g x + a * g (y + t)) =
        (a + b) * (g x + g (y + t)) by ring, hab]
      ring

/-- If utility is convex in log consumption, a fixed proportional increase in consumption
gives at least as much utility gain from a higher positive starting level. -/
theorem proportionalGain_mono_of_convexOn_logConsumption {u : ℝ → ℝ}
    (hu : ConvexOn ℝ Set.univ (fun t => u (Real.exp t))) {c₁ c₂ r : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hr : 1 ≤ r) :
    u (r * c₁) - u c₁ ≤ u (r * c₂) - u c₂ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h := convex_add_gain hu (Real.strictMonoOn_log.monotoneOn hc₁ hc₂ hc)
    (Real.log_nonneg hr)
  simpa [Real.exp_add, Real.exp_log hc₁, Real.exp_log hc₂, Real.exp_log hr0, mul_comm] using h

end MathEconLib.Decision
