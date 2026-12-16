/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.ReplayScoreRegret

/-!
# Axiom checks for the score-regret interface

Kept in a non-`module` test file because Lean does not allow `#print axioms` inside a
`module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.ScoreRegret.tv_le_sqrt_of_regret
#print axioms MathEconLib.Probability.ScoreRegret.abs_expect_sub_le_sqrt_of_regret
#print axioms MathEconLib.Probability.ScoreRegret.four_mul_tv_sq_le_card_mul_brierRegret
#print axioms MathEconLib.Probability.ScoreRegret.halfLaw_brier_sharp
#print axioms MathEconLib.Probability.ScoreRegret.not_exists_dimension_free_brier_constant
#print axioms MathEconLib.Probability.ScoreRegret.tv_le_sqrt_logRegret_div_two_of_pinsker
#print axioms MathEconLib.Probability.ScoreRegret.binaryPinsker
#print axioms MathEconLib.Probability.ScoreRegret.two_mul_tv_sq_le_logRegret
#print axioms MathEconLib.Probability.ScoreRegret.pinskerBound
#print axioms MathEconLib.Probability.ScoreRegret.tv_le_sqrt_logRegret_div_two
#print axioms MathEconLib.Probability.ScoreRegret.abs_expect_sub_le_sqrt_logRegret_div_two
#print axioms MathEconLib.DynamicProgramming.ReplayScoreRegret.abs_sub_le_of_scoreRegret_le
#print axioms MathEconLib.DynamicProgramming.ReplayScoreRegret.abs_sub_le_of_brierRegret_le
#print axioms MathEconLib.DynamicProgramming.ReplayScoreRegret.abs_sub_le_of_logRegret_le_of_pinsker
#print axioms MathEconLib.DynamicProgramming.ReplayScoreRegret.abs_sub_le_of_logRegret_le
#print axioms
  MathEconLib.DynamicProgramming.ReplayScoreRegret.two_mul_coarsePosteriorTV_sq_le_brierRewardDrop
#print axioms MathEconLib.Probability.ScoreRegret.logRegret_self
#print axioms MathEconLib.Probability.ScoreRegret.logRegret_nonneg_of_support
#print axioms
  MathEconLib.DynamicProgramming.ReplayScoreRegret.abs_sub_le_of_garbled_logRegret_le
