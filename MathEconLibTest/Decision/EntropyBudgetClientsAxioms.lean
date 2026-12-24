/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Decision.EntropyBudgetClients

/-!
# Axiom checks for the two global entropy-budget clients

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Decision

#print axioms probEvent_eventReweight
#print axioms klDivReal_eq_binaryKL_add
#print axioms binaryKL_le_klDivReal
#print axioms klDivReal_eventReweight
#print axioms isLeast_klDivReal_probEvent
#print axioms exists_mem_klBudgetSet_probEvent_eq_iff
#print axioms rowBudgetSet_subset_globalBudgetSet
#print axioms klDivReal_stress
#print axioms klDivReal_current
#print axioms stress_mem_globalBudgetSet
#print axioms stress_not_mem_rowBudgetSet
#print axioms current_mem_rowBudgetSet
#print axioms current_not_mem_globalBudgetSet
#print axioms loan_globalBudget_rowBudget_incomparable
