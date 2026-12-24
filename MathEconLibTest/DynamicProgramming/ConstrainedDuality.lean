/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.DynamicProgramming.ConstrainedDuality

/-!
# Strong duality for constrained control: axiom audit

Pins the axioms of finite Farkas and linear-programming duality and of strong duality for
finite discounted constrained control to the three standard ones. The worked client, its exact
optimal price and the falsifiers are in
`MathEconLibExamples.DynamicProgramming.ConstrainedJobSearchPrice`.
-/

set_option linter.privateModule false

open MathEconLib MathEconLib.DynamicProgramming

/--
info: 'MathEconLib.LinearProgramming.exists_nonneg_coeffs_of_forall_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LinearProgramming.exists_nonneg_coeffs_of_forall_nonneg

/--
info: 'MathEconLib.LinearProgramming.exists_optimal_of_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LinearProgramming.exists_optimal_of_feasible

/--
info: 'MathEconLib.LinearProgramming.not_primalFeasible_iff_exists_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LinearProgramming.not_primalFeasible_iff_exists_ray

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.exists_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.exists_certificate

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.exists_optimal_prices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.exists_optimal_prices

/--
info: 'MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem.not_feasible_iff_unbounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FiniteMarkovDecisionProblem.not_feasible_iff_unbounded
