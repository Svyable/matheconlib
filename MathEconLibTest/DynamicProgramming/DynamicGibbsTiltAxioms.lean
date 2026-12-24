/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.DynamicProgramming.DynamicGibbsTilt

/-!
# Axiom checks for the dynamic exponential tilt

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.DynamicProgramming.gibbsKernel_pmf_of_lt
#print axioms MathEconLib.DynamicProgramming.support_gibbsKernel
#print axioms MathEconLib.DynamicProgramming.pathLaw_gibbsKernel_mul
#print axioms MathEconLib.DynamicProgramming.exp_logPartition_root
#print axioms MathEconLib.DynamicProgramming.pathLaw_gibbsKernel
#print axioms MathEconLib.DynamicProgramming.support_pathLaw_gibbsKernel
#print axioms MathEconLib.DynamicProgramming.logPartition_root_eq_entropicCE
#print axioms MathEconLib.DynamicProgramming.klDivReal_pathLaw_gibbsKernel
#print axioms MathEconLib.DynamicProgramming.expect_add_klDivReal_div_eq
#print axioms MathEconLib.DynamicProgramming.trajectory_gap_stepwise
#print axioms MathEconLib.DynamicProgramming.markovGibbsKernel_pmf_of_lt
#print axioms MathEconLib.DynamicProgramming.logPartition_markov
#print axioms MathEconLib.DynamicProgramming.gibbsKernel_markov
