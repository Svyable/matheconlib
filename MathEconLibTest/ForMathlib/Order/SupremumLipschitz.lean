/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Public API and a second Bellman specialization for supremum error bounds. -/

set_option linter.privateModule false

open MathEconLib.Order MathEconLib.Probability NNReal

example {A X : Type*} [PseudoMetricSpace X] (menu : Set A)
    (objective : X → A → ℝ) (K : ℝ≥0) (hne : menu.Nonempty)
    (hbdd : ∀ x, BddAbove (objective x '' menu))
    (h : ∀ a ∈ menu, LipschitzWith K (fun x ↦ objective x a)) :
    LipschitzWith K (fun x ↦ sSup (objective x '' menu)) :=
  lipschitzWith_sSup_image menu objective K hne hbdd h

/-- An open, infinite menu does not need to attain its supremum.
The objectives differ by one, even though the identity has no maximum here. -/
example :
    |sSup ((fun a : ℝ ↦ a) '' Set.Iio (1 : ℝ)) -
      sSup ((fun a : ℝ ↦ a + 1) '' Set.Iio (1 : ℝ))| ≤ 1 := by
  apply abs_sSup_image_sub_sSup_image_le _ _ _ _
  · exact ⟨0, by change (0 : ℝ) < 1; norm_num⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact le_of_lt ha
  · refine ⟨2, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    change a < 1 at ha
    linarith
  · intro a _
    rw [abs_le]
    constructor <;> linarith

/-- Every feasible action in the open menu has a strictly better feasible action. -/
example (a : ℝ) (ha : a ∈ Set.Iio (1 : ℝ)) :
    ∃ b ∈ Set.Iio (1 : ℝ), a < b := by
  change a < 1 at ha
  refine ⟨(a + 1) / 2, ?_, ?_⟩
  · change (a + 1) / 2 < 1
    linarith
  · linarith

/-- Stochastic continuation specialization, factored through a row-wise bound.
The row hypothesis is precisely the bound provided by the pending PR #472;
this test deliberately does not copy that PR's expectation proof. -/
example {S A : Type*} [Fintype S] (menu : Finset A) (hne : menu.Nonempty)
    (r : A → ℝ) (P : A → FinDist S) (β : ℝ≥0) (v w : S → ℝ)
    (hrow : ∀ a ∈ menu, |(P a).expect v - (P a).expect w| ≤ ‖v - w‖) :
    |sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect v) '' (↑menu : Set A)) -
      sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect w) '' (↑menu : Set A))| ≤
      (β : ℝ) * ‖v - w‖ := by
  apply abs_sSup_image_sub_sSup_image_le _ _ _ _
    (show (↑menu : Set A).Nonempty from hne)
    ((menu.finite_toSet.image _).bddAbove) ((menu.finite_toSet.image _).bddAbove)
  intro a ha
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (hrow a ha) β.coe_nonneg
