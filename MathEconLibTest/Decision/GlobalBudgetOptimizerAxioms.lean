/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Decision.GlobalBudgetOptimizer

/-!
# Axiom checks for the exact worst case at every global budget

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Decision

#print axioms gibbsBudget_eq_shifted
#print axioms gibbsBudget_zero
#print axioms tendsto_gibbsBudget_atTop
#print axioms exists_gibbsBudget_eq
#print axioms exists_gibbs_optimizer
#print axioms isLeast_expect_klBudgetSet_zero
#print axioms exists_isLeast_expect_klBudgetSet
