/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.Decision.MenuLoss
import Mathlib.Tactic.NormNum

/-! Direction and units of the worst-loss comparison for an 80/20 prior. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

private noncomputable def prior : FinDist Bool :=
  ⟨fun s ↦ if s then 4 / 5 else 1 / 5, by intro s; cases s <;> norm_num, by norm_num⟩

private theorem mode : prior.IsMode true := by
  intro s
  cases s <;> norm_num [prior, FinDist.pmf, -FinDist.pmf_eq_coe]

example : menuLoss prior FinDist.pure (fun _ ↦ FinDist.pure ()) = 1 / 5 := by
  rw [menuLoss_perfect_noInfo prior true mode]
  norm_num [prior, FinDist.pmf, -FinDist.pmf_eq_coe]

example : menuLoss prior (fun _ ↦ FinDist.pure ()) FinDist.pure = 0 := by
  apply (menuLoss_eq_zero_iff _ _ _).mpr
  exact fun u ↦ decisionValue_noInfo_le _ _ u

example {A Y Z : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y] [Fintype Z]
    (P : Bool → FinDist Y) (Q : Bool → FinDist Z) (u : A → Bool → ℝ)
    (hu : ∀ a b t, |u b t - u a t| ≤ 200) :
    decisionValue prior P u - decisionValue prior Q u ≤ 40 := by
  refine (decisionValue_sub_le_menuLoss_mul prior P Q u (by norm_num : (0 : ℝ) < 200) hu).trans ?_
  refine (mul_le_mul_of_nonneg_right (menuLoss_le_one_sub_pmf prior P Q true)
    (by norm_num : (0 : ℝ) ≤ 200)).trans ?_
  norm_num [prior, FinDist.pmf, -FinDist.pmf_eq_coe]
