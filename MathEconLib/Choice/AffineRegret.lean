/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Two-report bounds for affine payoffs

For a report with slope `x` and intercept `b`, type `s` earns `s * x + b`.
The two cross-report comparisons below require access to each other's report.
A bound on each type's regret over its whole menu supplies these comparisons
only when the corresponding deviations are feasible.

The two-point converse varies the transfers. It does not certify a fixed
payment rule or implementability on a larger type space.
-/

@[expose] public section

namespace MathEconLib.Choice

variable {s t x y b c ε δ : ℝ}

/-- The loss budgets of the two types add. This version also covers coincident types. -/
theorem mul_slope_sub_le_of_affine_regret
    (hs : s * y + c ≤ s * x + b + ε) (ht : t * x + b ≤ t * y + c + δ) :
    (t - s) * (x - y) ≤ ε + δ := by
  linarith

/-- With a common regret budget, the maximum slope reversal falls inversely with type distance. -/
theorem slope_sub_le_of_affine_regret (hst : s < t)
    (hs : s * y + c ≤ s * x + b + ε) (ht : t * x + b ≤ t * y + c + ε) :
    x - y ≤ 2 * ε / (t - s) := by
  rw [le_div_iff₀ (sub_pos.mpr hst), mul_comm, two_mul]
  exact mul_slope_sub_le_of_affine_regret hs ht

/-- With two reports and freely chosen intercepts, the bound is sharp. Normalize the first
intercept to zero and let the lower type's deviation exhaust its budget. -/
theorem exists_intercept_iff_mul_slope_sub_le :
    (∃ c : ℝ, s * y + c ≤ s * x + ε ∧ t * x ≤ t * y + c + δ) ↔
      (t - s) * (x - y) ≤ ε + δ := by
  constructor
  · rintro ⟨c, hs, ht⟩
    exact mul_slope_sub_le_of_affine_regret (b := 0) (c := c)
      (by simpa using hs) (by simpa using ht)
  · intro h
    exact ⟨s * x + ε - s * y, by linarith, by linarith⟩

/-- A binary score pays `a₀, a₁` for the first report and `b₀, b₁` for the second.
If each truthful report is within `ε` of the other report at its own probability, the
difference of the two score spreads obeys the same bound. -/
theorem scoreSpread_sub_le_of_binary_regret {a₀ a₁ b₀ b₁ : ℝ} (hst : s < t)
    (hs : (1 - s) * b₀ + s * b₁ ≤ (1 - s) * a₀ + s * a₁ + ε)
    (ht : (1 - t) * a₀ + t * a₁ ≤ (1 - t) * b₀ + t * b₁ + ε) :
    (a₁ - a₀) - (b₁ - b₀) ≤ 2 * ε / (t - s) :=
  slope_sub_le_of_affine_regret (b := a₀) (c := b₀) hst (by linarith) (by linarith)

end MathEconLib.Choice
