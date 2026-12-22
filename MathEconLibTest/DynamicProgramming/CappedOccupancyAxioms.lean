/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.CappedOccupancy

/-!
# Axiom checks and controls for the capped occupancy bound

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.DynamicProgramming.CappedOccupancy

#print axioms cappedSeries_le
#print axioms linear_bound_exceeds_cap
#print axioms visitTV_succ_le
#print axioms stageGap_le
#print axioms abs_expect_sub_le_capped_of_visitation_domination
#print axioms abs_expect_sub_le_capped_of_scoreRegret
#print axioms abs_expect_sub_le_capped_of_stationary
#print axioms capped_needs_domination

/-- Falsifier control: at `γ = 1 / 2`, `a = 1`, the linear occupancy bound
`a / (1 - γ) ^ 2 = 4` exceeds the value range `1 / (1 - γ) = 2`, while the
capped series stays within the range. -/
example : (1 : ℝ) / (1 - 1 / 2) < 1 / (1 - 1 / 2) ^ 2 :=
  linear_bound_exceeds_cap (by norm_num) (by norm_num)

example : cappedSeries (1 / 2) 1 ≤ 2 := by
  have h := cappedSeries_le (γ := 1 / 2) (a := 1) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

/-- Boundary control: zero charge certifies zero loss. -/
example : cappedSeries (1 / 2) 0 = 0 := capped_needs_domination.1
