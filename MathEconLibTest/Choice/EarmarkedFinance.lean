/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.EarmarkedFinance
import Mathlib.Tactic.NormNum

/-! # Exact funding controls for lossy earmark reallocation -/

@[expose] public section

namespace MathEconLib.Examples.EarmarkedFinanceTest

open DevelopmentFinance EarmarkedFinance

def P : ℝ → Prop := Sponsor (fun p => p ≤ 3) 8
def Q : ℝ → Prop := Sponsor (fun p => p ≤ 2) 7

private theorem hP (z : ℝ) : P z ↔ 5 ≤ z := by
  unfold P
  rw [sponsor_iff (q := 8) (k := 3) (by norm_num) (by norm_num)
    (fun _ => Iff.rfl)]
  norm_num

private theorem hQ (z : ℝ) : Q z ↔ 5 ≤ z := by
  unfold Q
  rw [sponsor_iff (q := 7) (k := 2) (by norm_num) (by norm_num)
    (fun _ => Iff.rfl)]
  norm_num

theorem pooled_budget : Joint P Q 10 :=
  (joint_iff (by norm_num) (by norm_num) hP hQ _).mpr (by norm_num)

theorem lossy_earmarks_infeasible : ¬ Earmarked P Q 8 2 (1 / 2) 1 := by
  rw [residual_iff hP hQ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem exact_topup (g : ℝ) : (0 ≤ g ∧ Earmarked P Q 8 (2 + g) (1 / 2) 1) ↔ 3 / 2 ≤ g := by
  rw [topup_iff hP hQ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem attained_topup : Earmarked P Q 8 (2 + 3 / 2) (1 / 2) 1 := by
  left
  exact ⟨3, by norm_num, (hP _).mpr (by norm_num), (hQ _).mpr (by norm_num)⟩

theorem frictionless_feasible : Earmarked P Q 8 2 1 1 :=
  (frictionless_pooling (by norm_num) (by norm_num) hP hQ).mpr
    ((joint_iff (by norm_num) (by norm_num) hP hQ _).mpr (by norm_num))

end MathEconLib.Examples.EarmarkedFinanceTest
