/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.LogRegretEquality

/-!
# Axiom checks for the equality case of log-regret data processing

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.GarblingKernel.logSum_le
#print axioms MathEconLib.Probability.GarblingKernel.logSum_eq_iff
#print axioms MathEconLib.Probability.GarblingKernel.logSum_eq_iff_support_necessary
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_eq_sum_fiber
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_eq_of_ratio
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_eq_iff
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_lt_iff
#print axioms MathEconLib.Probability.GarblingKernel.ratioPreserved_pure
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_const_eq_iff
#print axioms
  MathEconLib.Probability.GarblingKernel.logRegret_garble_eq_iff_support_necessary
