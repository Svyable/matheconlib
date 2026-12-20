/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith

/-! Reward perturbations and sharpness for a perpetual cash flow. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

example {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) :
    ‖valueFunction M β hβ - valueFunction { M with reward := r } β hβ‖ ≤
      ε / (1 - (β : ℝ)) :=
  norm_valueFunction_sub_le_of_reward M β r hβ hε h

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
