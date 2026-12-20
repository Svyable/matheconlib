/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import MathEconLib.ForMathlib.Order.LipschitzSupremum
import Mathlib.Tactic.Linarith

/-!
# Reward sensitivity in a finite stochastic decision problem

Changing the reward on a feasible action by at most ε changes discounted
optimal value by at most ε / (1 - β), even when the maximizing action changes.
The first estimate also allows different transition laws when the analyst
can bound the score errors at the original optimal continuation alone.
-/

@[expose] public section

noncomputable section

open NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

-- As in the menu refactor in #649, identify the finite maximum by attainment.
private theorem update_eq_supremum (v : S → ℝ) (s : S) :
    bellman M β v s = sSup (score M β v s '' (↑(M.menu s) : Set A)) := by
  symm
  apply IsGreatest.csSup_eq
  obtain ⟨a, ha, he⟩ := attained M β v s
  refine ⟨⟨a, ha, he.symm⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact score_le_bellman M β v s hb

/-- Only score errors evaluated at the baseline optimal value enter the bound. -/
theorem norm_valueFunction_sub_le_of_score (N : Model S A) (hβ : β < 1)
    (hm : M.menu = N.menu) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ∀ a ∈ M.menu s,
      |score M β (valueFunction M β hβ) s a - score N β (valueFunction M β hβ) s a| ≤ ε) :
    ‖valueFunction M β hβ - valueFunction N β hβ‖ ≤ ε / (1 - (β : ℝ)) := by
  let v := valueFunction M β hβ
  have step : ‖bellman M β v - bellman N β v‖ ≤ ε := by
    rw [pi_norm_le_iff_of_nonneg hε]
    intro s
    rw [Pi.sub_apply, Real.norm_eq_abs, update_eq_supremum, update_eq_supremum, ← hm]
    exact abs_sSup_image_sub_le _ (M.available s) _ _ ε (h s)
  have residual : ‖v - valueFunction N β hβ‖ ≤ ‖v - bellman N β v‖ / (1 - (β : ℝ)) := by
    simpa only [dist_eq_norm, valueFunction] using (contracts N β hβ).dist_fixedPoint_le v
  rw [show bellman M β v = v from fixed M β hβ] at step
  have hd : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le)
  exact residual.trans (div_le_div_of_nonneg_right step hd)

/-- Uniform errors on feasible rewards with the original menus and transition laws.
No agreement of optimal policies or cross-state mixing condition is needed. -/
theorem norm_valueFunction_sub_le_of_reward (r : S → A → ℝ) (hβ : β < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - r s a| ≤ ε) :
    ‖valueFunction M β hβ - valueFunction { M with reward := r } β hβ‖ ≤
      ε / (1 - (β : ℝ)) := by
  refine norm_valueFunction_sub_le_of_score M β { M with reward := r } hβ rfl hε ?_
  intro s a ha
  simpa only [score, add_sub_add_right_eq_sub] using h s a ha

/-- Reprice actions under the new model at the old optimal continuation.
The loss in this comparison depends on the distance between the two new
transition laws. The actions need not be optimal in the original model. -/
theorem gap_loss_of_score_error (N : Model S A) (hβ : β < 1)
    (hm : M.menu = N.menu) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ∀ a ∈ M.menu s,
      |score M β (valueFunction M β hβ) s a - score N β (valueFunction M β hβ) s a| ≤ ε)
    (s : S) (a b : A) :
    gap N β (valueFunction M β hβ) s a b - gap N β (valueFunction N β hβ) s a b ≤
      (β : ℝ) * tv (N.row s a) (N.row s b) * (2 * (ε / (1 - (β : ℝ)))) := by
  have hv := norm_valueFunction_sub_le_of_score M β N hβ hm hε h
  have point (i : S) :
      |valueFunction M β hβ i - valueFunction N β hβ i| ≤ ε / (1 - (β : ℝ)) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (valueFunction M β hβ - valueFunction N β hβ) i).trans hv
  apply gap_loss
  intro i j
  linarith only [(abs_le.mp (point i)).2, (abs_le.mp (point j)).1]

/-- Certify a feasible action under changed rewards or transition laws without
computing the new value function. Each rival has its own error allowance. -/
theorem optimal_of_score_error (N : Model S A) (hβ : β < 1)
    (hm : M.menu = N.menu) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ∀ a ∈ M.menu s,
      |score M β (valueFunction M β hβ) s a - score N β (valueFunction M β hβ) s a| ≤ ε)
    (s : S) (a : A) (ha : a ∈ N.menu s)
    (margin : ∀ b ∈ N.menu s,
      (β : ℝ) * tv (N.row s a) (N.row s b) * (2 * (ε / (1 - (β : ℝ)))) ≤
        gap N β (valueFunction M β hβ) s a b) :
    score N β (valueFunction N β hβ) s a = valueFunction N β hβ s := by
  obtain ⟨b, hb, best⟩ := attained N β (valueFunction N β hβ) s
  have upper := score_le_bellman N β (valueFunction N β hβ) s ha
  rw [fixed] at best upper
  have loss := (gap_loss_of_score_error M β N hβ hm hε h s a b).trans (margin b hb)
  have hn : 0 ≤ gap N β (valueFunction N β hβ) s a b := by linarith only [loss]
  exact le_antisymm upper (best.trans_le (sub_nonneg.mp hn))

end MathEconLib.DynamicProgramming.StochasticBellman
