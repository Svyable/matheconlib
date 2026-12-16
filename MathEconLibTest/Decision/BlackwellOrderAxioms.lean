/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Decision.BlackwellOrder

/-!
# Axiom checks for the finite Blackwell theorem

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms MathEconLib.Decision.BlackwellOrder.decisionValue_le_of_isGarblingOf
#print axioms
  MathEconLib.Decision.BlackwellOrder.exists_kernel_weighted_eq_of_forall_decisionValue_le
#print axioms MathEconLib.Decision.BlackwellOrder.isGarblingOf_of_forall_decisionValue_le
#print axioms MathEconLib.Decision.BlackwellOrder.isGarblingOf_iff_forall_decisionValue_le
#print axioms MathEconLib.Decision.BlackwellOrder.decisionValue_le_of_forall_decisionValue_le
#print axioms MathEconLib.Decision.BlackwellOrder.exists_decisionValue_lt_of_not_isGarblingOf
#print axioms MathEconLib.Decision.BlackwellOrder.not_isGarblingOf_of_zero_mass_prior
