/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.PublicInformationFloors
import Mathlib.Tactic.NormNum

/-! # Exact ranking reversal of before-risk and after-risk welfare floors -/

@[expose] public section

namespace MathEconLibTest.Welfare.PublicInformationFloors

open MathEconLib.Welfare MathEconLib.Welfare.PublicInformation MathEconLib.Probability

private theorem bool_floor {X : Type*} (u : Bool → X → ℝ) (x : X) :
    floorScore u x = min (u false x) (u true x) := by
  unfold floorScore
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ false))
      (Finset.inf'_le _ (Finset.mem_univ true))
  · apply Finset.le_inf'
    intro i _
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Risky action rotates the beneficiary; safe action pays both equally. -/
noncomputable def payoff (i ω a : Bool) : ℝ :=
  if a then 1 / 2 else if i = ω then 2 else 0

/-- A fair two-state prior. -/
noncomputable def prior : FinDist Bool := FinDist.uniform

/-- No information about the realized state. -/
noncomputable def blind (_ : Bool) : FinDist Unit := FinDist.pure ()

/-- The common policy chooses one deterministic action. -/
noncomputable def chooseAction (a : Bool) (_ : Unit) : FinDist Bool := FinDist.pure a

/-- The risky rotating-beneficiary action gives each agent expected utility one, but
a realized worst utility of zero in both states. -/
theorem risky_exact :
    exAnteFloor prior blind payoff (chooseAction false) = 1 ∧
    exPostFloor prior blind payoff (chooseAction false) = 0 := by
  constructor
  · norm_num [exAnteFloor, bool_floor, kernelValue, prior, blind, chooseAction,
      FinDist.finMixture_pure_left, FinDist.expect_pure, FinDist.expect_eq_sum,
      smul_eq_mul, FinDist.uniform_pmf, Fintype.sum_bool, payoff]
  · norm_num [exPostFloor, bool_floor, kernelValue, prior, blind, chooseAction,
      FinDist.finMixture_pure_left, FinDist.expect_pure, FinDist.expect_eq_sum,
      smul_eq_mul, FinDist.uniform_pmf, Fintype.sum_bool, payoff]

/-- The balanced safe action yields one half under both criteria. -/
theorem balanced_exact :
    exAnteFloor prior blind payoff (chooseAction true) = 1/2 ∧
    exPostFloor prior blind payoff (chooseAction true) = 1/2 := by
  constructor
  · norm_num [exAnteFloor, bool_floor, kernelValue, prior, blind, chooseAction,
      FinDist.finMixture_pure_left, FinDist.expect_pure, FinDist.expect_eq_sum,
      smul_eq_mul, FinDist.uniform_pmf, Fintype.sum_bool, payoff]
  · norm_num [exPostFloor, bool_floor, kernelValue, prior, blind, chooseAction,
      FinDist.finMixture_pure_left, FinDist.expect_pure, FinDist.expect_eq_sum,
      smul_eq_mul, FinDist.uniform_pmf, Fintype.sum_bool, payoff]

/-- Neither welfare ordering can stand in for the other, even without information. -/
theorem ranking_reversal :
    exAnteFloor prior blind payoff (chooseAction true) <
      exAnteFloor prior blind payoff (chooseAction false) ∧
    exPostFloor prior blind payoff (chooseAction false) <
      exPostFloor prior blind payoff (chooseAction true) := by
  rw [risky_exact.1, risky_exact.2, balanced_exact.1, balanced_exact.2]
  norm_num

end MathEconLibTest.Welfare.PublicInformationFloors
