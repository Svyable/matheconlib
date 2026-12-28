/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.ReserveRisk
import MathEconLibTest.Probability.FinDistRewardVariance
import Mathlib.Tactic.NormNum

/-! # Recovery after a first-period breach -/

open MathEconLib.Probability FinDist RewardVarianceTest

example :
    FinDist.uniform.expect (fun i ↦ breach RewardVarianceTest.flip pay 1 2 i 0) = 1 / 2 ∧
    FinDist.uniform.expect (fun i ↦ rewardEval RewardVarianceTest.flip pay
      (fun z ↦ if 1 ≤ z then 1 else 0) 2 i 0) = 0 := by
  norm_num [breach, rewardEval, RewardVarianceTest.flip, pay, expect_pure,
    expect_eq_sum, Fintype.sum_bool, uniform_pmf, pure_pmf]
  decide
