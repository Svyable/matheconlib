/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.PandoraReport
import Mathlib.Tactic.NormNum

/-! # Exact information premium in the existing correlated prize model -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Pandora

namespace MathEconLibTest.Choice.PandoraReport

/-- A free report reveals the common binary prize state from the existing Pandora correlated
example. Only one final box is available, the outside option is fixed at zero. -/
def gains (y : Bool) : ℝ :=
  reportGain FinDist.uniform id Correlated.prizes false 0 (1 / 2) y

def blind : Bool → FinDist Unit := fun _ ↦ FinDist.pure ()

theorem report_gains : gains false = -(1 / 4) ∧ gains true = 3 / 4 := by
  constructor <;>
    norm_num [gains, reportGain, Correlated.prizes, excess, FinDist.expect_eq_sum,
      Fintype.sum_bool, FinDist.uniform_pmf, smul_eq_mul]

/-- The coarse report merges the profitable and unprofitable inspection decisions. -/
theorem exact_information_premium :
    reportValue gains = 3 / 4 ∧ reportValue (garbledGain gains blind) = 1 / 2 ∧
      reportValue gains - reportValue (garbledGain gains blind) = 1 / 4 := by
  have hf := report_gains.1
  have ht := report_gains.2
  have fine : reportValue gains = 3 / 4 := by
    norm_num [reportValue, Fintype.sum_bool, hf, ht]
  have coarse : reportValue (garbledGain gains blind) = 1 / 2 := by
    norm_num [reportValue, garbledGain, blind, Fintype.sum_bool, Fintype.sum_unique, hf, ht]
  exact ⟨fine, coarse, by rw [fine, coarse]; norm_num⟩

/-- Observing the first identical box yield zero identifies a negative gain for inspecting the
other at outside option zero, although ignoring the report would give positive gain. This
is a conditional diagnostic, not another complete adaptive policy proof. -/
theorem correlated_low_report :
    gains false < 0 ∧ 0 < garbledGain gains blind () := by
  rw [report_gains.1]
  norm_num [garbledGain, blind, Fintype.sum_bool, report_gains.1, report_gains.2]

end MathEconLibTest.Choice.PandoraReport
