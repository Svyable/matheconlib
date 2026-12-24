/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Decision.GibbsBudgetMonotone

/-!
# Axiom checks for the monotone Gibbs budget

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Decision

#print axioms gibbsBudget_eq
#print axioms hasDerivAt_gibbsBudget
#print axioms gibbsVar_nonneg
#print axioms continuous_gibbsBudget
#print axioms monotoneOn_gibbsBudget
#print axioms gibbsBudget_const
