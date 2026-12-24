/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.KullbackLeiblerChainRule
import MathEconLib.Probability.FinDist.Pinsker

/-!
# Axiom checks for the two-stage divergence chain rule and Pinsker

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.FinDist.compProd_support_subset_iff
#print axioms MathEconLib.Probability.FinDist.klDivReal_compProd
#print axioms MathEconLib.Probability.FinDist.klDiv_compProd
#print axioms MathEconLib.Probability.FinDist.log_expect_exp_le
#print axioms MathEconLib.Probability.FinDist.two_mul_sq_expect_sub_le_klDivReal
#print axioms MathEconLib.Probability.FinDist.tv_eq_expect_sub
#print axioms MathEconLib.Probability.FinDist.two_mul_tv_sq_le_klDivReal
#print axioms MathEconLib.Probability.FinDist.tv_le_sqrt_klDivReal_div_two
#print axioms MathEconLib.Probability.FinDist.abs_expect_sub_le_mul_sqrt_klDivReal
