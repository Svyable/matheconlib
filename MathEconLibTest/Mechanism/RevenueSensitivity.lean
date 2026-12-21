/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! # A separating transfer and a transfer that misses the ceiling -/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Probability.FinDist
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

private noncomputable def fee (t : Bool) : ℝ := if t then 7 else 2

example : |(FinDist.pure true).expect fee - (FinDist.pure false).expect fee| =
    (7 - 2) / 2 * ∑ t, |(FinDist.pure true).pmf t - (FinDist.pure false).pmf t| := by
  apply (expect_shift_sharp _ _ (p := fee) (a := 2) (b := 7)
    (by intro t; cases t <;> norm_num [fee])).2.mpr
  left
  intro t
  cases t <;> norm_num [fee, pure_pmf]

example : ¬ extremeTransfer (FinDist.pure true) (FinDist.pure false) fee 2 8 := by
  intro h
  have ht := (h true).1 (by norm_num [pure_pmf])
  norm_num [fee] at ht

#print axioms expect_shift_sharp
#print axioms schedule_contraction_le
#print axioms optimized_revenue_endpoints
#print axioms optimized_revenue_least_coefficient
#print axioms optimized_schedule_least_coefficient
#print axioms optimized_revenue_shift
