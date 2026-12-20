/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith

/-! Public reward sensitivity bounds and a sharp perpetual payment example. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (r : S → A → ℝ) {ε : ℝ}

example (hr : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) (v : S → ℝ) (s : S) :
    |bellman M β v s - bellman { M with reward := r } β v s| ≤ ε :=
  abs_bellman_sub_le_of_reward M β r hr v s

example (hβ : β < 1) (hε : 0 ≤ ε) (hr : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) :
    dist (valueFunction M β hβ) (valueFunction { M with reward := r } β hβ) ≤
      ε / (1 - (β : ℝ)) :=
  dist_valueFunction_le_of_reward M β r hβ hε hr

private noncomputable def annuity (c : ℝ) : Model Unit Unit where
  menu := fun _ ↦ {()}
  available := fun _ ↦ Finset.singleton_nonempty _
  reward := fun _ _ ↦ c
  row := fun _ _ ↦ FinDist.pure ()

private theorem annuity_value (c : ℝ) (hβ : β < 1) :
    valueFunction (annuity c) β hβ () = c / (1 - (β : ℝ)) := by
  obtain ⟨a, _, h⟩ := attained (annuity c) β (valueFunction (annuity c) β hβ) ()
  rw [fixed] at h
  change _ = c + (β : ℝ) * (FinDist.pure ()).expect (valueFunction (annuity c) β hβ) at h
  rw [FinDist.expect_pure] at h
  apply (eq_div_iff (contracts (annuity c) β hβ).one_sub_K_pos.ne').2
  linarith only [h]

-- A permanent payment error attains the bound at every discount below one.
example (hβ : β < 1) (hε : 0 ≤ ε) :
    |valueFunction (annuity ε) β hβ () - valueFunction (annuity 0) β hβ ()| =
      ε / (1 - (β : ℝ)) := by
  rw [annuity_value, annuity_value, zero_div, sub_zero,
    abs_of_nonneg (div_nonneg hε (contracts (annuity ε) β hβ).one_sub_K_pos.le)]
