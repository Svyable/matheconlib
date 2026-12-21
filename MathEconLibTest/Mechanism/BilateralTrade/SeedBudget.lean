/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Mechanism.BilateralTrade.SeedBudget

/-!
# Fixed public seed budgets
-/

open MathEconLib.Mechanism.BilateralTrade

/-- Seven fair bits on the 101-value grid. -/
private theorem sevenBits : SplitBudget 99 128 3185 :=
  checkSplits_iff.mp (by decide +kernel)

example : EqualSeeds 99 2 128 (·.IsBudgetBalanced) ((↑(3185 : ℕ) : ℝ) / ↑(128 : ℕ)) :=
  sevenBits.realize (by decide)

example {m : ℕ} {r : ℝ} (h : EqualSeeds 99 m 128 (·.IsNoDeficit) r) :
    (↑(3185 : ℕ) : ℝ) / ↑(128 : ℕ) ≤ r := by
  have lower := h.rank_bound 49 50 64 65 (by decide) (by decide)
  rw [show min (65 * 49) (64 * 50) = (3185 : ℕ) by decide] at lower
  exact lower
