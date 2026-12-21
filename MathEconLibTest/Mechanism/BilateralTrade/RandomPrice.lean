/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Mechanism.BilateralTrade.RandomPrice
import Mathlib.Tactic.NormNum

/-!
# Sharp pricing guarantees with public randomization
-/

open MathEconLib.Mechanism MathEconLib.Mechanism.BilateralTrade

example (k m : ℕ) (hk : 0 < k) (hm : 2 ≤ m) :
    IsLeast {r | LotteryFeasible (k + 2) m (·.IsNoDeficit) r} (lotteryValue k) ∧
    IsLeast {r | LotteryFeasible (k + 2) m (·.IsBudgetBalanced) r} (lotteryValue k) :=
  lottery_frontier hk hm

-- Three ticks allow zero loss. A fourth makes the minimax loss half a tick.
example : lotteryValue 1 = 0 ∧ lotteryValue 2 = 1 / 2 := by
  norm_num [lotteryValue]

-- An exact balanced guarantee and a lower bound even with many unused messages.
example : LotteryFeasible 101 2 (·.IsBudgetBalanced) (2450 / 99) := by
  have h := lottery_attain (k := 99) (m := 2) (by decide) (by decide)
  rw [show lotteryValue 99 = 2450 / 99 by norm_num [lotteryValue]] at h
  exact h

example : ¬ LotteryFeasible 101 1000 (·.IsNoDeficit) 24 := by
  intro h
  have h' := (lottery_frontier (k := 99) (m := 1000) (by decide) (by decide)).1.2 h
  norm_num [lotteryValue] at h'
