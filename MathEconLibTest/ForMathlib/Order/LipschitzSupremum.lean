/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Public signatures and an infinite, nonattaining menu for #488. -/

set_option linter.privateModule false

open MathEconLib NNReal

example {A : Type*} (M : Set A) (hM : M.Nonempty)
    (f g : A → ℝ) (hf : BddAbove (f '' M)) (hg : BddAbove (g '' M))
    (C : ℝ) (h : ∀ a ∈ M, |f a - g a| ≤ C) :
    |sSup (f '' M) - sSup (g '' M)| ≤ C :=
  abs_sSup_image_sub_le M hM f g hf hg C h

example {A X : Type*} [PseudoMetricSpace X]
    (M : Set A) (hM : M.Nonempty) (f : A → X → ℝ) (K : ℝ≥0)
    (hb : ∀ x, BddAbove ((fun a => f a x) '' M))
    (h : ∀ a ∈ M, LipschitzWith K (f a)) :
    LipschitzWith K (fun x => sSup ((fun a => f a x) '' M)) :=
  lipschitzWith_sSup_image M hM f K hb h

-- A strict upper bound on every feasible action need not be attained.
private theorem openMenu_bdd (x : ℝ) :
    BddAbove ((fun a : ℝ => x + a) '' Set.Iio 0) := by
  refine ⟨x, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have h : a < 0 := ha
  linarith

private theorem openMenu_value (x : ℝ) :
    sSup ((fun a : ℝ => x + a) '' Set.Iio 0) = x := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨x - 1, -1, by change (-1 : ℝ) < 0; linarith, by ring⟩
    · rintro _ ⟨a, ha, rfl⟩
      have h : a < 0 := ha
      linarith
  · by_contra! h
    let a := (sSup ((fun a : ℝ => x + a) '' Set.Iio 0) - x) / 2
    have ha : a ∈ Set.Iio (0 : ℝ) := by
      change a < 0
      dsimp [a]
      linarith
    have hle := le_csSup (openMenu_bdd x)
      (Set.mem_image_of_mem (fun a : ℝ => x + a) ha)
    dsimp [a] at hle
    linarith

example (x : ℝ) :
    ∀ a ∈ Set.Iio (0 : ℝ), x + a < sSup ((fun a : ℝ => x + a) '' Set.Iio 0) := by
  intro a ha
  rw [openMenu_value]
  have h : a < 0 := ha
  linarith

-- The actual supremum theorem applies even though no action maximizes.
example :
    LipschitzWith 1 (fun x : ℝ => sSup ((fun a : ℝ => x + a) '' Set.Iio 0)) := by
  apply lipschitzWith_sSup_image (Set.Iio (0 : ℝ))
    (show (Set.Iio (0 : ℝ)).Nonempty from ⟨-1, by change (-1 : ℝ) < 0; linarith⟩)
    (fun a x : ℝ => x + a) 1 openMenu_bdd
  intro a _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show (x + a) - (y + a) = x - y by ring]

open MathEconLib.Probability

/-- Stochastic continuation specialization with the actual row-wise bound
from #472. No additional MDP carrier or hypothesis on the transition rows. -/
private theorem stochastic_sup_sub_le {S A : Type*} [Fintype S]
    (menu : Finset A) (hne : menu.Nonempty)
    (r : A → ℝ) (P : A → FinDist S) (β : ℝ≥0) (v w : S → ℝ) :
    |sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect v) '' (↑menu : Set A)) -
      sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect w) '' (↑menu : Set A))| ≤
      (β : ℝ) * ‖v - w‖ := by
  apply abs_sSup_image_sub_le _
    (show (↑menu : Set A).Nonempty from hne) _ _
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

/-- The direct stop/continue client of #474 uses Mathlib's constant-max rule.
The contraction argument follows Robert Kirkby's LeanEconomics MDP.isContractionOn_T
at 0d9ef27d23dede6661b9ffeb71d653cf37a426cc, specialized to a terminal stop
branch and FinDist continuation; unlike that source, zero discount is allowed.
No public stopping model or lifetime-policy result is introduced here. -/
example {S : Type*} [Fintype S] (P : S → FinDist S) (c e : S → ℝ)
    (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (fun (v : S → ℝ) s ↦
      max (e s) (c s + (β : ℝ) * (P s).expect v)) := by
  have hcont (s : S) : LipschitzWith β
      (fun (v : S → ℝ) ↦ c s + (β : ℝ) * (P s).expect v) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    have hrow := (P s).abs_expect_sub_le_of_forall v w (C := ‖v - w‖) (fun t ↦ by
      have h := norm_le_pi_norm (v - w) t
      change ‖v t - w t‖ ≤ ‖v - w‖ at h
      simpa only [Real.norm_eq_abs] using h)
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg β.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hrow β.coe_nonneg
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖max (e s) (c s + (β : ℝ) * (P s).expect v) -
    max (e s) (c s + (β : ℝ) * (P s).expect w)‖ ≤ (β : ℝ) * ‖v - w‖
  simpa only [dist_eq_norm] using ((hcont s).const_max (e s)).dist_le_mul v w

/-- Sharpness: with one state, zero rewards and deterministic continuation,
the stop/continue value difference at inputs 1 and 0 attains the factor β.
Thus the uniform pointwise bound cannot be improved for all such problems. -/
example (β : ℝ≥0) :
    |max (0 : ℝ) ((β : ℝ) * (FinDist.pure ()).expect (fun _ ↦ (1 : ℝ))) -
      max 0 ((β : ℝ) * (FinDist.pure ()).expect (fun _ ↦ (0 : ℝ)))| = (β : ℝ) := by
  simp only [FinDist.expect_pure, mul_one, mul_zero, max_self, sub_zero,
    max_eq_right β.coe_nonneg, abs_of_nonneg β.coe_nonneg]

/-- At discount one, the same stopping operator fixes every nonnegative
constant. Strict discounting matters for a universal uniqueness theorem. -/
example (x : ℝ) (hx : 0 ≤ x) :
    Function.IsFixedPt
      (fun (v : Unit → ℝ) (_ : Unit) ↦ max (0 : ℝ) ((FinDist.pure ()).expect v))
      (fun _ ↦ x) := by
  change (fun _ : Unit ↦ max (0 : ℝ) ((FinDist.pure ()).expect (fun _ ↦ x))) =
    (fun _ ↦ x)
  funext s
  simp only [FinDist.expect_pure, max_eq_right hx]
