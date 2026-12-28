/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/

import MathEconLib.GameTheory.Adoption
import MathEconLibExamples.GameTheory.TippingPoints

/-!
# Axiom audit for the tipping-points lane

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside modules. Every declaration below must depend only on the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.
-/

-- Trunk T1–T5
#print axioms MathEconLib.MonotoneOperator.closureFrom_subset_of_forall_subset
#print axioms MathEconLib.MonotoneOperator.exists_stable_iterate
#print axioms MathEconLib.MonotoneOperator.closureFrom_eq_iterateFrom_of_stable
#print axioms MathEconLib.MonotoneOperator.subset_closureFrom
#print axioms MathEconLib.MonotoneOperator.closureFrom_closed
#print axioms MathEconLib.MonotoneOperator.closureFrom_le_of_closed
#print axioms MathEconLib.MonotoneOperator.closureFrom_mono_operator
#print axioms MathEconLib.MonotoneOperator.closureFrom_closureFrom
#print axioms MathEconLib.MonotoneOperator.FairSequence.eventually_eq_closureFrom
#print axioms MathEconLib.MonotoneOperator.FairSequence.eventually_eq_of_fair

-- Branch 1: equilibria, cascade, certificate, falsifier, T5 corollary
#print axioms MathEconLib.GameTheory.AdoptionGame.cascade_isEquilibrium
#print axioms MathEconLib.GameTheory.AdoptionGame.leastEquilibrium_isEquilibrium
#print axioms MathEconLib.GameTheory.AdoptionGame.greatestEquilibrium_isEquilibrium
#print axioms MathEconLib.GameTheory.AdoptionGame.leastEquilibrium_eq_cascade
#print axioms MathEconLib.GameTheory.AdoptionGame.cascade_eventually_eq_of_fair
#print axioms MathEconLib.GameTheory.AdoptionGame.exists_candidate_le_of_cascade_eq_univ
#print axioms MathEconLib.GameTheory.AdoptionGame.cascade_eq_univ_of_sStar_le
#print axioms MathEconLib.GameTheory.AdoptionGame.cascade_ne_univ_of_lt_sStar
#print axioms MathEconLib.GameTheory.AdoptionGame.antiGain_no_equilibrium

-- Demos
#print axioms MathEconLibExamples.TippingPoints.networkGame_cascade_one
#print axioms MathEconLibExamples.TippingPoints.networkGame_isTippingPoint_one
#print axioms MathEconLibExamples.TippingPoints.adoption_threshold_policy
#print axioms MathEconLibExamples.TippingPoints.adoptionValue_eq_valueFunction
