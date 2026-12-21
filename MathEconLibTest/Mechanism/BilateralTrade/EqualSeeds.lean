/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Mechanism.BilateralTrade.EqualSeeds

/-!
# Equal-seed minima and the fixed-bit obstruction
-/

open MathEconLib.Mechanism.BilateralTrade

example : SeedMinimum 99 2 99 := odd_minimum 49 (by decide)

example : SeedMinimum 100 2 98 := even_minimum (a := 49) (by decide) (by decide)

example (bits : ℕ) :
    ¬ EqualSeeds 99 1000 (2 ^ bits) (·.IsNoDeficit) (lotteryValue 99) :=
  fair_bits_impossible (a := 49) (by decide) bits

example : SeedMinimum 1 2 1 := odd_minimum 0 (by decide)
example : SeedMinimum 2 2 2 := two_minimum (by decide)
example : SeedMinimum 4 2 2 := even_minimum (a := 1) (by decide) (by decide)
