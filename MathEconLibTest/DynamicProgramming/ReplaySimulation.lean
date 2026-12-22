/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
Checked application of the Brier-to-discounted-value bridge.

Each period a fair signal moves the probability of a true bit to `3/4` or `1/4`, and the agent
earns one when the bit matches the signal. Erasing the signal costs `Δ = 1/8` in optimal Brier
reward. With discount `1/2` the rich value is `3/2` and the replay value is `1`. The bridge
bounds the loss by `4/5`, and the survival example attains `4/5` at the same row error.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.BinaryRecovery
open MathEconLib.DynamicProgramming.ReplaySimulation

namespace MathEconLibTest.ReplaySimulation

/-- Fine posterior of the bit. -/
noncomputable def guessPosterior : Bool → ℝ := fun b => if b then 1 / 2 + 1 / 4 else 1 / 2 - 1 / 4

theorem guessPosterior_mem (y : Bool) : 0 ≤ guessPosterior y ∧ guessPosterior y ≤ 1 := by
  cases y <;> norm_num [guessPosterior]

/-- Reward one when the bit equals the fine (or reconstructed) signal. -/
noncomputable def matchReward (_ : Unit) (x : Bool × (Unit × Bool)) : ℝ :=
  if x.1 = x.2.2 then 1 else 0

theorem coarsePosterior_guess (z : Unit) :
    coarsePosterior erasedFairSignal guessPosterior z = 1 / 2 := by
  simp only [coarsePosterior, Fintype.sum_bool, erasedFairSignal_apply, guessPosterior,
    ite_true, Bool.false_eq_true, ite_false]
  norm_num

theorem rich_value :
    IsDiscountedValue (fun _ : Unit => finePosteriorLaw erasedFairSignal guessPosterior
      guessPosterior_mem) matchReward (fun _ _ => ()) (1 / 2) (fun _ => 3 / 2) := by
  intro s
  simp only [finePosteriorLaw, binaryLaw_apply, bitSignalMass, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_unique, erasedFairSignal_apply, guessPosterior, matchReward,
    ite_true, Bool.false_eq_true, ite_false]
  norm_num

theorem replay_value :
    IsDiscountedValue (fun _ : Unit => coarsePosteriorLaw erasedFairSignal guessPosterior
      guessPosterior_mem) matchReward (fun _ _ => ()) (1 / 2) (fun _ => 1) := by
  intro s
  simp only [coarsePosteriorLaw, binaryLaw_apply, bitSignalMass, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_unique, erasedFairSignal_apply, coarsePosterior_guess,
    matchReward, ite_true, Bool.false_eq_true, ite_false]
  norm_num

theorem brierRewardDrop_guess : brierRewardDrop erasedFairSignal guessPosterior ≤ 1 / 8 :=
  ((coarsePosteriorTV_erasedFairSignal_eq (1 / 4 : ℝ) (by norm_num)).2).le.trans (by norm_num)

/-- The bridge bounds the discounted loss from erasing the signal by `4/5`. -/
theorem replay_loss_le : |(3 / 2 : ℝ) - 1| ≤ 4 / 5 := by
  have h := abs_sub_le_of_brierRewardDrop_le (fun _ : Unit => erasedFairSignal)
    (fun _ => guessPosterior) (fun _ => guessPosterior_mem) matchReward (fun _ _ => ())
    rich_value replay_value
    (fun _ x => by unfold matchReward; split_ifs <;> norm_num)
    (fun _ x => by unfold matchReward; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) (fun _ => brierRewardDrop_guess) ()
  have hs : Real.sqrt ((1 / 8 : ℝ) / 2) = 1 / 4 := by
    rw [show (1 / 8 : ℝ) / 2 = (1 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at h
  convert h using 1
  norm_num

/-- The same row error `1/4` and discount `1/2` attain the bound `4/5` in the survival example. -/
theorem survival_loss_eq :
    aliveValue 0 (1 / 2) true - aliveValue (1 / 4) (1 / 2) true = 4 / 5 := by
  rw [(sharp_example (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2]
  norm_num

/-- The general bound applied to the survival example gives exactly the attained loss. -/
theorem survival_loss_le :
    |aliveValue 0 (1 / 2) true - aliveValue (1 / 4) (1 / 2) true| ≤ 4 / 5 := by
  have h := abs_sub_le_of_rowTV_le _ _ aliveReward aliveNext
    (isDiscountedValue_aliveValue 0 (1 / 2) le_rfl zero_le_one (by norm_num) (by norm_num))
    (isDiscountedValue_aliveValue (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun s ω => by unfold aliveReward; split_ifs <;> norm_num)
    (fun s ω => by unfold aliveReward; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) (fun _ => (rowTV_deathCoin (1 / 4) (by norm_num) (by norm_num)).le)
    true
  convert h using 1
  norm_num

end MathEconLibTest.ReplaySimulation
