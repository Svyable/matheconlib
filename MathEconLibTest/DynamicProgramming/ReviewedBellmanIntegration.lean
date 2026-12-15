/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import MathEconLib.ForMathlib.Order.LipschitzSupremum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stochastic finite-menu and stopping clients of the reviewed #494 API.
Fork-only integration for #488; the public Bellman signature is unchanged. -/

set_option linter.privateModule false

open MathEconLib NNReal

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
    (show (↑menu : Set A).Nonempty from hne) _ _ _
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
