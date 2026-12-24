/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.DynamicProgramming.ConstrainedOccupancy

/-!
# Constrained occupancy: axiom audit

Pins the axioms of the occupancy correspondence and of the primal and dual certificates to the
three standard ones. The worked client and its falsifier are in
`MathEconLibExamples.DynamicProgramming.ConstrainedJobSearch`.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming MathEconLib.GameTheory

/--
info: 'MathEconLib.GameTheory.StrategicGame.StationaryEvaluation.expect_eq_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StrategicGame.StationaryEvaluation.expect_eq_of_flow

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.occupancyMeasure_policyOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.occupancyMeasure_policyOf

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.occupancyMeasure_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.occupancyMeasure_eq_iff

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.exists_policy_iff_exists_occupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.exists_policy_iff_exists_occupancy

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.dualBound_sub_pair_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.dualBound_sub_pair_eq

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.pair_eq_dualBound_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.pair_eq_dualBound_iff

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.policyOf_optimal_of_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.policyOf_optimal_of_certificate

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.value_le_lagrangianBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.value_le_lagrangianBound
