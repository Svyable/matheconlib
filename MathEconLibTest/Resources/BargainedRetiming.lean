/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Resources.BargainedRetiming
import Mathlib.Tactic.NormNum

/-!
# Bargained retiming regression
-/

set_option linter.privateModule false

open MathEconLibExamples.Extraction
open MathEconLibExamples.Extraction.Retiming
open MathEconLib.Competition.BilateralBargaining

example : move casePlan 1 false = 0 ∧ move casePlan 1 true = 2 := by
  norm_num [move, casePlan]

example : LeftIR (11/12) (lateGain caseMargin casePlan 1 0)
    (earlyGain caseMargin casePlan 1) (120/11) := by
  norm_num [LeftIR, lateGain_eq, earlyGain_eq, caseMargin, discounted]

example :
    move casePlan 1 ∈ feasible 2 ∧
    profit caseMargin (move casePlan 1) - profit caseMargin casePlan = 10/11 ∧
    ¬ Implementable (9/10) 1 (lateGain caseMargin casePlan 1 0)
      (earlyGain caseMargin casePlan 1) ∧
    Implementable (11/12) 1 (lateGain caseMargin casePlan 1 0)
      (earlyGain caseMargin casePlan 1) ∧
    ¬ StrictlyImplementable (11/12) 1 (lateGain caseMargin casePlan 1 0)
      (earlyGain caseMargin casePlan 1) :=
  friction_boundary
