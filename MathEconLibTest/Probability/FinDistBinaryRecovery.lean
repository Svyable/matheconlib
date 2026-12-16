/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of binary posterior recovery from Brier reward. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.BinaryRecovery

namespace MathEconLibTest.FinDistBinaryRecovery

/-- A fair fine signal that moves the bit probability to `3/4` or `1/4`. -/
noncomputable def guessPosterior : Bool → ℝ := fun b => if b then 1 / 2 + 1 / 4 else 1 / 2 - 1 / 4

/-- Erasing the signal costs `1/8` in optimal Brier reward and moves the law by exactly `1/4`. -/
theorem erasure_values :
    coarsePosteriorTV erasedFairSignal guessPosterior = 1 / 4 ∧
      brierRewardDrop erasedFairSignal guessPosterior = 1 / 8 := by
  obtain ⟨h₁, h₂⟩ := coarsePosteriorTV_erasedFairSignal_eq (1 / 4 : ℝ) (by norm_num)
  exact ⟨h₁, h₂.trans (by norm_num)⟩

theorem sqrt_half_drop : Real.sqrt (brierRewardDrop erasedFairSignal guessPosterior / 2) = 1 / 4 := by
  rw [erasure_values.2, show (1 / 8 : ℝ) / 2 = (1 / 4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Bet on the fine signal: reward one when the bit equals it. -/
noncomputable def matchSignal (y b : Bool) : ℝ := if b = y then 1 else 0

/-- The square-root bound is attained by the erasure, so the bound equals the actual error. -/
theorem matchSignal_payoff_gap :
    |∑ zy, ∑ b : Bool, (bitSignalMass erasedFairSignal (fun zy => guessPosterior zy.2) b zy -
      bitSignalMass erasedFairSignal (fun zy => coarsePosterior erasedFairSignal guessPosterior zy.1)
        b zy) * matchSignal zy.2 b| ≤ 1 / 4 := by
  have h := abs_payoff_sub_le_sqrt erasedFairSignal guessPosterior matchSignal
    (fun y b => by unfold matchSignal; split_ifs <;> norm_num)
    (fun y b => by unfold matchSignal; split_ifs <;> norm_num)
  rwa [sqrt_half_drop] at h

end MathEconLibTest.FinDistBinaryRecovery
