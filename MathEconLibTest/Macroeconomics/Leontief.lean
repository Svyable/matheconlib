/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefUpgrade
public import MathEconLibExamples.Macroeconomics.LeontiefRecycling
import Mathlib.Tactic.NormNum

/-!
# Leontief shock boundaries and investment regressions
-/

@[expose] public section

namespace MathEconLibTest.Leontief

open Matrix MathEconLibExamples.Leontief

private theorem zeroProd : Productive (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩

/-- Starting from zero, unit self-use is singular and an off-diagonal shock is unrestricted. -/
theorem attained :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    Productive (Z + single 0 0 (1 / 2)) ∧
    ¬ IsUnit (1 - (Z + single 0 0 1)) ∧
    ¬ Productive (Z + single 0 0 1) ∧
    ¬ Productive (Z + single 0 0 2) ∧
    ∀ u : ℝ, 0 ≤ u → Productive (Z + single 0 1 u) := by
  intro Z
  have hn : ∀ i j, 0 ≤ Z i j := fun _ _ ↦ le_rfl
  refine ⟨(shock_iff hn zeroProd (by norm_num : (0 : ℝ) ≤ 1 / 2) 0 0).mpr ?_,
    shock_singular ((inverse_iff hn).mp zeroProd).1 ?_, ?_, ?_,
    fun u hu ↦ no_feedback hn zeroProd ?_ hu⟩
  · norm_num [Z]
  · norm_num [Z]
  · rw [shock_iff hn zeroProd zero_le_one]
    norm_num [Z]
  · rw [shock_iff hn zeroProd (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Z]
  · norm_num [Z, Matrix.one_apply]

/-- At cap four, the higher ratio loses on net surplus. -/
theorem ratio_reversal : (3 : ℝ) / 1 > 8 / 4 ∧ (3 : ℝ) - 1 < 8 - 4 := by norm_num

/-- Equal fees give the same order for both objectives. -/
theorem common_fee (x y c : ℝ) (hc : 0 < c) :
    x / c ≤ y / c ↔ x - c ≤ y - c := by
  rw [div_le_div_iff_of_pos_right hc, sub_le_sub_iff_right]

/-- Check that both applications are available in the joint build. -/
theorem joint_gain :
    Recycling.cost (1 / 2) 1 - Recycling.cost (1 / 2) 0 = 2 :=
  Recycling.overlapping_savings.2.2.1

end MathEconLibTest.Leontief
