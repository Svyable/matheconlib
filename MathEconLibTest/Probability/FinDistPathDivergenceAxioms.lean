/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.PathDivergence

/-!
# Axiom checks for the adaptive path divergence chain rule

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Probability.FinDist.pathLaw_support_subset_iff
#print axioms MathEconLib.Probability.FinDist.klDiv_pathLaw
#print axioms MathEconLib.Probability.FinDist.klDiv_pathLaw_ne_top_iff
#print axioms MathEconLib.Probability.FinDist.klDivReal_pathLaw
#print axioms MathEconLib.Probability.FinDist.abs_expect_pathLaw_sub_le
#print axioms MathEconLib.Probability.FinDist.abs_expect_pathLaw_sub_le_of_forall_klDiv_le
