/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.BrierSharp

/-!
# Axiom checks for the exact Brier dimension cost

Kept in a non-`module` test file because Lean does not allow `#print axioms` inside a
`module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.ScoreRegret.odd_card_mul_tv_sq_le_brierRegret
#print axioms MathEconLib.Probability.ScoreRegret.odd_card_brier_constant_mul_tv_sq_le
#print axioms MathEconLib.Probability.ScoreRegret.tv_le_sqrt_odd_brierRegret
#print axioms MathEconLib.Probability.ScoreRegret.oddHalfLaw_tv
#print axioms MathEconLib.Probability.ScoreRegret.oddHalfLaw_brierRegret
#print axioms MathEconLib.Probability.ScoreRegret.odd_brier_constant_sharp
#print axioms MathEconLib.Probability.ScoreRegret.even_brier_constant_sharp
