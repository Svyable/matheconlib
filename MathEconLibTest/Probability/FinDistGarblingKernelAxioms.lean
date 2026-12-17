/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.GarblingKernel

/-!
# Axiom checks for the garbling-kernel bridge

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.GarblingKernel.tv_garble_le
#print axioms MathEconLib.Probability.GarblingKernel.brierRegret_not_contracts
#print axioms MathEconLib.Probability.GarblingKernel.tv_garble_le_sqrt_of_regret
#print axioms
  MathEconLib.Probability.GarblingKernel.abs_expect_garble_sub_le_sqrt_of_regret
#print axioms MathEconLib.Probability.GarblingKernel.tv_garble_const_collapse
#print axioms MathEconLib.Probability.GarblingKernel.isGarblingOf_refl
#print axioms MathEconLib.Probability.GarblingKernel.IsGarblingOf.trans
#print axioms MathEconLib.Probability.GarblingKernel.isGarblingOf_const
#print axioms MathEconLib.Probability.GarblingKernel.not_isGarblingOf_state_dependent
#print axioms MathEconLib.Probability.GarblingKernel.expect_joint_garbling
#print axioms MathEconLib.Probability.GarblingKernel.pullback_mem_Icc
#print axioms MathEconLib.Probability.GarblingKernel.tv_joint_garbling_le
#print axioms MathEconLib.Probability.GarblingKernel.tv_joint_eq_sum
#print axioms MathEconLib.Probability.GarblingKernel.tv_joint_le_sqrt_of_regret
#print axioms
  MathEconLib.Probability.GarblingKernel.tv_joint_le_sqrt_of_regret_uniform
#print axioms
  MathEconLib.Probability.GarblingKernel.abs_expect_joint_sub_le_sqrt_of_regret
#print axioms
  MathEconLib.Probability.GarblingKernel.tv_joint_garbling_le_sqrt_of_regret
#print axioms
  MathEconLib.Probability.GarblingKernel.tv_joint_eq_zero_of_regret_le_zero
#print axioms
  MathEconLib.Probability.GarblingKernel.tv_joint_single_state_certificate_insufficient
#print axioms MathEconLib.Probability.GarblingKernel.garble_support
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_le
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_le_of_le
#print axioms MathEconLib.Probability.GarblingKernel.tv_garble_le_sqrt_of_logRegret
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_const
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_pure
#print axioms MathEconLib.Probability.GarblingKernel.logRegret_garble_support_necessary
