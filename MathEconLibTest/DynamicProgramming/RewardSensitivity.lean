/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reward perturbations and sharpness for a perpetual cash flow. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

example {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) :
    ‖valueFunction M β hβ - valueFunction { M with reward := r } β hβ‖ ≤
      ε / (1 - (β : ℝ)) :=
  norm_valueFunction_sub_le_of_reward M β r hβ hε h

-- When actions have identical transitions, even a tied best reward suffices.
example {S A : Type*} [Fintype S] (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (hm : M.menu = N.menu) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ∀ a ∈ M.menu s,
      |score M β (valueFunction M β hβ) s a - score N β (valueFunction M β hβ) s a| ≤ ε)
    (s : S) (a : A) (ha : a ∈ N.menu s)
    (rows : ∀ b ∈ N.menu s, N.row s a = N.row s b)
    (pay : ∀ b ∈ N.menu s, N.reward s b ≤ N.reward s a) :
    score N β (valueFunction N β hβ) s a = valueFunction N β hβ s := by
  apply optimal_of_score_error M β N hβ hm hε h s a ha
  intro b hb
  unfold gap score
  rw [rows b hb, add_sub_add_right_eq_sub]
  have hz : tv (N.row s b) (N.row s b) = 0 := by simp [tv]
  rw [hz, mul_zero, zero_mul]
  exact sub_nonneg.mpr (pay b hb)

private noncomputable def perpetuity (r : ℝ) : Model Unit Unit where
  menu _ := {()}
  available _ := Finset.singleton_nonempty _
  reward _ _ := r
  row _ _ := FinDist.pure ()

private theorem perpetuity_value (β : ℝ≥0) (hβ : β < 1) (r : ℝ) :
    valueFunction (perpetuity r) β hβ = fun _ ↦ r / (1 - (β : ℝ)) := by
  symm
  apply (contracts (perpetuity r) β hβ).fixedPoint_unique
  funext s
  obtain ⟨a, _, he⟩ := attained (perpetuity r) β (fun _ ↦ r / (1 - (β : ℝ))) s
  rw [he, score, FinDist.expect_const]
  change r + (β : ℝ) * (r / (1 - (β : ℝ))) = r / (1 - (β : ℝ))
  have hd : 1 - (β : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (show (β : ℝ) < 1 from hβ))
  linarith only [mul_div_cancel₀ r hd]

-- Raising every payment from zero to ε attains the bound at the only state.
example (β : ℝ≥0) (hβ : β < 1) (ε : ℝ) (hε : 0 ≤ ε) :
    |valueFunction (perpetuity ε) β hβ () - valueFunction (perpetuity 0) β hβ ()| =
      ε / (1 - (β : ℝ)) := by
  rw [perpetuity_value, perpetuity_value, zero_div, sub_zero, abs_of_nonneg]
  exact div_nonneg hε (sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le))

-- A unit bonus is paid on a positive report. With probability p the report is
-- reversed. Only the payment depends on the report, not the transition row.
private noncomputable def bonus (p q : unitInterval) : ℝ :=
  (FinDist.mixture q (FinDist.pure true) (FinDist.pure false)).expect
    (fun success ↦ if success then 1 - (p : ℝ) else (p : ℝ))

-- Two estimates of success probability differ by at most δ. At p = 1/2 the
-- entire valuation error disappears, even when the optimal actions can tie.
example {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (p : unitInterval) (q q' : S → A → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s, ∀ a ∈ M.menu s, |(q s a : ℝ) - (q' s a : ℝ)| ≤ δ) :
    ‖valueFunction { M with reward := fun s a ↦ bonus p (q s a) } β hβ -
      valueFunction { M with reward := fun s a ↦ bonus p (q' s a) } β hβ‖ ≤
      |1 - 2 * (p : ℝ)| * δ / (1 - (β : ℝ)) := by
  refine norm_valueFunction_sub_le_of_reward
    { M with reward := fun s a ↦ bonus p (q s a) } β (fun s a ↦ bonus p (q' s a)) hβ
    (mul_nonneg (abs_nonneg _) hδ) ?_
  intro s a ha
  change |bonus p (q s a) - bonus p (q' s a)| ≤ _
  have diff : bonus p (q s a) - bonus p (q' s a) =
      (1 - 2 * (p : ℝ)) * ((q s a : ℝ) - (q' s a : ℝ)) := by
    unfold bonus
    rw [FinDist.expect_mixture, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
    simp [smul_eq_mul]
    ring
  rw [diff, abs_mul]
  exact mul_le_mul_of_nonneg_left (h s a ha) (abs_nonneg _)
