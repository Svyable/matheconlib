/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.DobrushinLogRegret

/-!
# Axiom checks for strong data processing

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_le_of_minorization
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_le_doeblinCoeff
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_le_of_minorization
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_le_doeblinCoeff
#print axioms MathEconLib.Probability.GarblingKernel.doeblinCoeff_le_of_minorization
#print axioms MathEconLib.Probability.GarblingKernel.doeblinCoeff_nonneg
#print axioms MathEconLib.Probability.GarblingKernel.doeblinCoeff_le_one
#print axioms MathEconLib.Probability.GarblingKernel.tv_garble_le_of_row_bound
#print axioms MathEconLib.Probability.GarblingKernel.tv_garble_le_dobrushin_mul
#print axioms MathEconLib.Probability.GarblingKernel.isLeast_tv_garble_dobrushin
#print axioms MathEconLib.Probability.GarblingKernel.tv_le_of_minorization
#print axioms MathEconLib.Probability.GarblingKernel.dobrushin_le_doeblinCoeff
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_erasure
#print axioms MathEconLib.Probability.GarblingKernel.isLeast_logRegret_contraction_erasure
#print axioms MathEconLib.Probability.GarblingKernel.sum_max_garble_le_dobrushin
#print axioms MathEconLib.Probability.GarblingKernel.mul_log_sub_eq_integral
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_eq_integral
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_le_dobrushin
#print axioms MathEconLib.Probability.GarblingKernel.mutualInfo_garble_le_dobrushin
#print axioms MathEconLib.Probability.GarblingKernel.dobrushin_erasure
#print axioms MathEconLib.Probability.GarblingKernel.isLeast_logRegret_contraction_erasure_dobrushin
