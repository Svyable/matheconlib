/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Decision.GlobalEntropyBudget

/-!
# Axiom checks for one global entropy budget

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Decision.mem_klBudgetSet_iff
#print axioms MathEconLib.Decision.entropicCE_sub_le_expect_of_mem_klBudgetSet
#print axioms MathEconLib.Decision.entropicCE_sub_le_robustExpect
#print axioms MathEconLib.Decision.entropicCE_sub_gibbsBudget_div
#print axioms MathEconLib.Decision.isLeast_expect_klBudgetSet_gibbsBudget
#print axioms MathEconLib.Decision.robustExpect_gibbsBudget
#print axioms MathEconLib.Decision.isLeast_pathLaw_gibbsKernel
#print axioms MathEconLib.Decision.pathLaw_gibbsKernel_mem_klBudgetSet
#print axioms MathEconLib.Decision.klDivReal_eq_klDivReal_add_expect_log
#print axioms MathEconLib.Decision.klDivReal_conditionalOn
#print axioms MathEconLib.Decision.isLeast_expect_klBudgetSet_of_saturated
#print axioms MathEconLib.Decision.le_klDivReal_of_expect_eq_min
#print axioms MathEconLib.Decision.exists_mem_klBudgetSet_expect_eq_min_iff
