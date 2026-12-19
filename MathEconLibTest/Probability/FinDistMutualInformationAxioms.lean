/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.MutualInformation

/-!
# Axiom checks for mutual information and its data processing

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.GarblingKernel.logRegret_joint_eq_sum
#print axioms MathEconLib.Probability.GarblingKernel.signalMarginal_garble
#print axioms MathEconLib.Probability.GarblingKernel.signalMarginal_support
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_eq_sum
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_nonneg
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_le
#print axioms MathEconLib.Probability.GarblingKernel.IsGarblingOf.mutualInfo_le
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_const
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_pure_prior
#print axioms MathEconLib.Probability.GarblingKernel.posteriorPreserved_iff
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_eq_iff
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_lt_iff
#print axioms MathEconLib.Probability.GarblingKernel.garble_bayesReverse
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_eq_iff_isGarblingOf
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_eq_of_isGarblingOf
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_eq_iff_prior_free
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_eq_iff_isGarblingOf_support_necessary
