/-
Copyright (c) 2026 Sven Hardy Benson (Svyable). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (Svyable)
-/
import MathEconLib

/-!
# Axiom checks for Cantelli's inequality

These checks are kept in a non-`module` test file because Lean does not allow
`#print axioms` inside a `module`. The default test target builds this file and
records the results in CI.
-/

#print axioms ProbabilityTheory.integral_sq_add_const_centered
#print axioms ProbabilityTheory.meas_ge_le_variance_cantelli_shift
#print axioms ProbabilityTheory.meas_ge_le_variance_cantelli
#print axioms ProbabilityTheory.meas_ge_le_evariance_cantelli
#print axioms ProbabilityTheory.meas_ge_le_variance_cantelli_apply
#print axioms ProbabilityTheory.cantelli_two_point_mean
#print axioms ProbabilityTheory.cantelli_two_point_sq
#print axioms ProbabilityTheory.cantelli_two_point_tail
#print axioms ProbabilityTheory.cantelli_two_point_memLp
#print axioms ProbabilityTheory.cantelli_sharp
#print axioms ProbabilityTheory.cantelli_sharp_eq
