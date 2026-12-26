/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib
import Mathlib.Tactic

/-! Audit of the exact bounded-span action-pruning tariff. -/
open MathEconLib.DynamicProgramming.StochasticBellman

#print axioms expect_sub_le_tv_box
#print axioms expect_sub_eq_tv_mask
#print axioms deletionGap_le_tariff
#print axioms deletionTariff_attained
