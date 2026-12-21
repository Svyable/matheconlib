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

example : EqualSeeds 4 2 2 (·.IsBudgetBalanced) ((2 : ℕ) / (2 : ℝ)) := by
  apply SplitBudget.realize (by decide)
  intro a b hab
  by_cases ha : a = 0
  · exact ⟨0, by decide, by simp [ha], by simp⟩
  by_cases hb : b = 0
  · exact ⟨2, by decide, by simp, by simp [hb]⟩
  by_cases hu : a = 1
  · exact ⟨0, by decide, by simp [hu], by simp⟩
  by_cases hv : b = 1
  · exact ⟨2, by decide, by simp, by simp [hv]⟩
  exact ⟨1, by decide, by omega, by omega⟩
