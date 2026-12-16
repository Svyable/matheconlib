/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.PinskerSharp

/-!
# Axiom checks for Pinsker sharpness

Kept in a non-`module` test file because Lean does not allow `#print axioms` inside a
`module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.ScoreRegret.tv_bernLaw_fair
#print axioms MathEconLib.Probability.ScoreRegret.logRegret_bernLaw_le
#print axioms MathEconLib.Probability.ScoreRegret.pinsker_constant_two_sharp
#print axioms MathEconLib.Probability.ScoreRegret.not_exists_better_log_radius
