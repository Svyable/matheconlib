/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import MathEconLib.ForMathlib.Order.LipschitzSupremum

/-!
# Sensitivity of discounted values to reward errors

A change in the reward table preserves menus and transition laws by construction.
Only feasible entries need error bounds. The maximizing actions may change.
-/

@[expose] public section

open NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

private theorem menu_sup (v : S → ℝ) (s : S) :
    bellman M β v s = sSup (score M β v s '' (↑(M.menu s) : Set A)) := by
  symm
  apply IsGreatest.csSup_eq
  obtain ⟨a, ha, heq⟩ := attained M β v s
  refine ⟨⟨a, ha, heq.symm⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact score_le_bellman M β v s hb

variable (r : S → A → ℝ) {ε : ℝ}

/-- With a common continuation table, maximization cannot amplify reward errors. -/
theorem abs_bellman_sub_le_of_reward
    (hr : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) (v : S → ℝ) (s : S) :
    |bellman M β v s - bellman { M with reward := r } β v s| ≤ ε := by
  rw [menu_sup, menu_sup]
  refine abs_sSup_image_sub_le _ (M.available s) _ _ _ ?_
  intro a ha
  simpa only [score, add_sub_add_right_eq_sub] using hr s a ha

/-- A uniform feasible reward error accumulates by at most the discounted
geometric sum. No mixing condition on the transition laws is needed. -/
theorem dist_valueFunction_le_of_reward (hβ : β < 1) (hε : 0 ≤ ε)
    (hr : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) :
    dist (valueFunction M β hβ) (valueFunction { M with reward := r } β hβ) ≤
      ε / (1 - (β : ℝ)) := by
  refine (contracts M β hβ).dist_fixedPoint_fixedPoint_of_dist_le'
    (bellman { M with reward := r } β) (fixed M β hβ)
    (fixed { M with reward := r } β hβ) ?_
  intro v
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_bellman_sub_le_of_reward M β r hr v s

end MathEconLib.DynamicProgramming.StochasticBellman
