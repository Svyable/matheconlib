/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.DiscountedShapley

/-!
# Discounted certificates on finite history laws

A stationary saddle inequality holds conditional on every observed history, not
just for opponents whose actions depend on the current state. The missing
bridge is the law of total expectation across histories. At each time the
history type may be different; only its finite law and state projection enter.

The next state marginal must equal the mixture of conditional transition rows.
This is an explicit consistency obligation, not an assumed history-space
construction. The resulting payoff certificates apply to any finite history
trace satisfying that obligation. No Markov assumption on the opponent is
needed. The theorem does not construct the law of a full infinite play.

Reference: Lloyd S. Shapley (1953), Stochastic Games.
https://doi.org/10.1073/pnas.39.10.1095
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.ShapleyTrace

variable {S : Type*} [Fintype S]
variable {H : ℕ → Type*} [∀ t, Fintype (H t)]

/-- The state marginal of a finite history law, expressed using existing finite mixtures. -/
def historyStateMarginal (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (t : ℕ) : FinDist S := by
  classical
  exact FinDist.finMixture (μ t) (fun h ↦ FinDist.pure (state t h))

/-- Observing a function of the state agrees with its expectation over histories. -/
theorem expect_historyStateMarginal (μ : ∀ t, FinDist (H t))
    (state : ∀ t, H t → S) (t : ℕ) (v : S → ℝ) :
    (historyStateMarginal μ state t).expect v =
      (μ t).expect (fun h ↦ v (state t h)) := by
  classical
  rw [historyStateMarginal, FinDist.expect_finMixture]
  simp only [FinDist.expect_pure]

/-- Marginal consistency gives the tower identity for the next state's value. -/
theorem history_value_step (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (row : ∀ t, H t → FinDist S)
    (hflow : ∀ t, historyStateMarginal μ state (t + 1) =
      FinDist.finMixture (μ t) (row t))
    (t : ℕ) (v : S → ℝ) :
    (μ (t + 1)).expect (fun h ↦ v (state (t + 1) h)) =
      (μ t).expect (fun h ↦ (row t h).expect v) := by
  have he := congrArg (fun d : FinDist S ↦ d.expect v) (hflow t)
  rw [expect_historyStateMarginal, FinDist.expect_finMixture] at he
  exact he

private theorem abs_history_expect_le {X : Type*} [Fintype X] (d : FinDist X)
    (f : X → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |d.expect f| ≤ C := by
  have h := d.abs_expect_sub_le_of_forall f (fun _ ↦ 0) (C := C)
    (fun x ↦ by simpa only [sub_zero] using hf x)
  simpa only [FinDist.expect_const, sub_zero] using h

/-- A lower one-step certificate at each history implies the infinite discounted
lower guarantee, even when the rows and rewards vary among histories at the same state. -/
theorem history_discounted_lower (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (row : ∀ t, H t → FinDist S) (reward : ∀ t, H t → ℝ) (v : S → ℝ)
    (hflow : ∀ t, historyStateMarginal μ state (t + 1) =
      FinDist.finMixture (μ t) (row t))
    {C : ℝ} (hr : ∀ t h, |reward t h| ≤ C)
    (hstep : ∀ t h, v (state t h) ≤ reward t h + β * (row t h).expect v) :
    (μ 0).expect (fun h ↦ v (state 0 h)) ≤
      ∑' t, β ^ t * (μ t).expect (reward t) := by
  apply infinite_horizon_certificate β hβ hβ₁
    (fun t ↦ (μ t).expect (reward t))
    (fun t ↦ (μ t).expect (fun h ↦ v (state t h))) (C := C) (D := ‖v‖)
  · intro t
    exact abs_history_expect_le _ _ (hr t)
  · intro t
    exact abs_history_expect_le _ _ (fun h ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (state t h))
  · intro t
    have he := (μ t).expect_mono _ _ (hstep t)
    change (μ t).expect (fun h ↦ v (state t h)) ≤
      (μ t).expect (reward t + β • (fun h ↦ (row t h).expect v)) at he
    rw [FinDist.expect_add, FinDist.expect_smul] at he
    rw [history_value_step μ state row hflow t v]
    exact he

/-- The dual certificate requires no additional assumptions about the history. -/
theorem history_discounted_upper (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (row : ∀ t, H t → FinDist S) (reward : ∀ t, H t → ℝ) (v : S → ℝ)
    (hflow : ∀ t, historyStateMarginal μ state (t + 1) =
      FinDist.finMixture (μ t) (row t))
    {C : ℝ} (hr : ∀ t h, |reward t h| ≤ C)
    (hstep : ∀ t h, reward t h + β * (row t h).expect v ≤ v (state t h)) :
    (∑' t, β ^ t * (μ t).expect (reward t)) ≤
      (μ 0).expect (fun h ↦ v (state 0 h)) := by
  apply infinite_horizon_upper β hβ hβ₁
    (fun t ↦ (μ t).expect (reward t))
    (fun t ↦ (μ t).expect (fun h ↦ v (state t h))) (C := C) (D := ‖v‖)
  · intro t
    exact abs_history_expect_le _ _ (hr t)
  · intro t
    exact abs_history_expect_le _ _ (fun h ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (state t h))
  · intro t
    have he := (μ t).expect_mono _ _ (hstep t)
    change (μ t).expect (reward t + β • (fun h ↦ (row t h).expect v)) ≤
      (μ t).expect (fun h ↦ v (state t h)) at he
    rw [FinDist.expect_add, FinDist.expect_smul] at he
    rw [history_value_step μ state row hflow t v]
    exact he

end MathEconLib.GameTheory.ShapleyTrace
