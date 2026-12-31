/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Welfare.WelfareTargets
import Mathlib.Tactic.NormNum

/-!
# Welfare target price controls

Two available actions pay groups (2,-1) and (-1,2), respectively.
The half-and-half lottery benefits each group by one half above zero;
both actions have total welfare one. Requiring (1,1) is impossible.
-/

@[expose] public noncomputable section
open Matrix BigOperators MathEconLibExamples.WelfareTargets

namespace MathEconLibTest.WelfareTargets

def utility (g i : Bool) : ℝ := if g = i then 2 else -1

def resource : Matrix Unit Bool ℝ := 0

def halfWeight (_ : Bool) : ℝ := 1/2

/-- Half-and-half achieves the exact coordinatewise gain, not just its sum. -/
theorem half_gain : Meets resource 0 utility (fun _ => 1/2) halfWeight := by
  refine ⟨fun _ => ?_,?_,fun _ => ?_,fun g => ?_⟩
  · norm_num [halfWeight]
  · norm_num [halfWeight,Fintype.sum_bool]
  · norm_num [resource,Matrix.mulVec,dotProduct]
  · change 1/2 ≤ ∑ i : Bool, utility g i * halfWeight i
    cases g <;> norm_num [utility,halfWeight,Fintype.sum_bool]

/-- The group prices are both one, resource price zero and mass price one.
Each action has covered weighted utility one, but the target bill is -1. -/
theorem impossible_certificate :
    ColumnCovers resource utility 0 (fun _ => 1) 1 ∧
      bill (0 : Unit → ℝ) (fun _ : Bool => 1) 0 (fun _ => 1) 1 = -1 := by
  refine ⟨⟨fun _ => le_rfl,fun _ => zero_le_one,fun i => ?_⟩,?_⟩
  · change (∑ g : Bool, utility g i * 1) ≤ (∑ r : Unit, (0 : ℝ) * 0) + 1
    cases i <;> norm_num [utility,Fintype.sum_bool]
  · norm_num [bill,dotProduct,Fintype.sum_bool]

/-- Failure of the more ambitious target has an actual native dual certificate. -/
theorem impossible_target : ¬ ∃ w, Meets resource 0 utility (fun _ => 1) w := by
  apply (not_exists_meets_iff_separation resource 0 utility (fun _ => 1)).mpr
  refine ⟨0,fun _ => 1,1,impossible_certificate.1,?_⟩
  rw [impossible_certificate.2]
  norm_num

/-- Falsifier: failure of the fixed target does not imply Pareto efficiency. -/
theorem smaller_target_still_improves :
    (¬ ∃ w, Meets resource 0 utility (fun _ => 1) w) ∧
      ∃ w, Meets resource 0 utility 0 w ∧ ∃ g, (0 : ℝ) < (Matrix.mulVec utility w) g := by
  refine ⟨impossible_target,?_⟩
  apply (exists_gain_iff resource 0 utility 0).mp
  refine ⟨fun _ => 1/2,fun _ => by norm_num,⟨false,by norm_num⟩,halfWeight,?_⟩
  simpa only [Pi.zero_apply,zero_add] using half_gain

end MathEconLibTest.WelfareTargets
