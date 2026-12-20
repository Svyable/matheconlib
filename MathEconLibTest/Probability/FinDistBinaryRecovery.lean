/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib

/-! # Public binary recovery signatures -/

open MathEconLib.Probability MathEconLib.Probability.BinaryRecovery

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

example (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    brierRewardDrop w p = 2 * ∑ zy, w zy * (p zy.2 true - coarsePosterior w p zy.1) ^ 2 :=
  brierRewardDrop_eq w p

example (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    (∑ y, ∑ b : Bool,
      |(∑ z, bitSignalMass w (fun zy => p zy.2 true) b (z, y)) -
        ∑ z, bitSignalMass w (fun zy => coarsePosterior w p zy.1) b (z, y)|) / 2 ≤
      Real.sqrt (brierRewardDrop w p / 2) :=
  fineSignalTV_le_sqrt w p

example (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    brierRewardDrop w p / 2 - coarsePosteriorTV w p ^ 2 =
      ∑ i, w i * (|p i.2 true - coarsePosterior w p i.1| - coarsePosteriorTV w p) ^ 2 :=
  coarsePosteriorTV_slack w p

example (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    brierRewardDrop w p / 2 = coarsePosteriorTV w p ^ 2 ↔
      ∀ i : Z × Y, 0 < w i → |p i.2 true - coarsePosterior w p i.1| = coarsePosteriorTV w p :=
  coarsePosteriorTV_tight_iff w p

example (w : FinDist (Z × Y)) (p : Y → FinDist Bool) (g : Y → Bool) :
    brierRewardDrop w p / 2 = guessingGain w p g ^ 2 ↔
      ∀ i : Z × Y, 0 < w i →
        (if g i.2 then p i.2 true - coarsePosterior w p i.1
          else coarsePosterior w p i.1 - p i.2 true) = guessingGain w p g :=
  guessingGain_tight_iff w p g

#print axioms MathEconLib.Probability.BinaryRecovery.coarsePosteriorTV_slack
#print axioms MathEconLib.Probability.BinaryRecovery.coarsePosteriorTV_tight_iff
#print axioms MathEconLib.Probability.BinaryRecovery.guessingGain_tight_iff
