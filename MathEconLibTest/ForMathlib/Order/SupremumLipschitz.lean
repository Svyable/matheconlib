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

/-- Stochastic continuation specialization with the actual row-wise bound
from #472. No additional MDP carrier or hypothesis on the transition rows. -/
private theorem stochastic_sup_sub_le {S A : Type*} [Fintype S]
    (menu : Finset A) (hne : menu.Nonempty)
    (r : A → ℝ) (P : A → FinDist S) (β : ℝ≥0) (v w : S → ℝ) :
    |sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect v) '' (↑menu : Set A)) -
      sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect w) '' (↑menu : Set A))| ≤
      (β : ℝ) * ‖v - w‖ := by
  apply abs_sSup_image_sub_sSup_image_le _ _ _ _
    (show (↑menu : Set A).Nonempty from hne)
    ((menu.finite_toSet.image _).bddAbove) ((menu.finite_toSet.image _).bddAbove)
  intro a _
  have hrow := (P a).abs_expect_sub_le_of_forall v w (C := ‖v - w‖) (fun s ↦ by
    have h := norm_le_pi_norm (v - w) s
    change ‖v s - w s‖ ≤ ‖v - w‖ at h
    simpa only [Real.norm_eq_abs] using h)
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left hrow β.coe_nonneg

/-- The same shared comparison gives contraction for the stochastic continuation
operator on finite real state values. The operator is a test-local expression,
not a new public stochastic model. -/
example {S A : Type*} [Fintype S] (menu : S → Finset A)
    (hne : ∀ s, (menu s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (fun (v : S → ℝ) s ↦
      sSup ((fun a ↦ r s a + (β : ℝ) * (P s a).expect v) '' (↑(menu s) : Set A))) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖sSup ((fun a ↦ r s a + (β : ℝ) * (P s a).expect v) '' (↑(menu s) : Set A)) -
    sSup ((fun a ↦ r s a + (β : ℝ) * (P s a).expect w) '' (↑(menu s) : Set A))‖ ≤
    (β : ℝ) * ‖v - w‖
  rw [Real.norm_eq_abs]
  exact stochastic_sup_sub_le (menu s) (hne s) (r s) (P s) β v w
