/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for the Bellman operator with stochastic continuation values. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming MathEconLib.Probability NNReal Function

variable {S A : Type*} [Fintype S]

example (M : S → Set A) (r : S → A → ℝ) (P : S → A → FinDist S) (β : ℝ≥0)
    (v : S → ℝ) (s : S) :
    stochasticBellman M r P β v s =
      sSup ((fun a => r s a + (β : ℝ) * (P s a).expect v) '' M s) :=
  rfl

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (v w : S → ℝ) :
    ‖stochasticBellman M r P β v - stochasticBellman M r P β w‖ ≤ (β : ℝ) * ‖v - w‖ :=
  norm_stochasticBellman_sub_le M hM r P β v w

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (stochasticBellman M r P β) :=
  stochasticBellman_contractingWith M hM r P β hβ

example [DecidableEq S] (D : FiniteDecisionProblem S A) (β : ℝ≥0) (v : S → ℝ) :
    D.bellman β v = stochasticBellman (fun s => (↑(D.feasible s) : Set A)) D.reward
      (fun s a => FinDist.pure (D.transition s a)) β v :=
  D.bellman_eq_stochasticBellman_pure β v

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    stochasticBellman M r P β (stochasticValueFunction M hM r P β hβ) =
      stochasticValueFunction M hM r P β hβ :=
  stochasticBellman_stochasticValueFunction M hM r P β hβ

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ)
    (hv : stochasticBellman M r P β v = v) :
    v = stochasticValueFunction M hM r P β hβ :=
  eq_stochasticValueFunction M hM r P β hβ hv

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - stochasticValueFunction M hM r P β hβ‖ ≤
      ‖v - stochasticBellman M r P β v‖ / (1 - (β : ℝ)) :=
  norm_sub_stochasticValueFunction_le M hM r P β hβ v

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖(stochasticBellman M r P β)^[n] v - stochasticValueFunction M hM r P β hβ‖ ≤
      ‖v - stochasticBellman M r P β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) :=
  norm_iterate_sub_stochasticValueFunction_le M hM r P β hβ v n

example (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (stochasticBellman M r P β)^[n] v) Filter.atTop
      (nhds (stochasticValueFunction M hM r P β hβ)) :=
  tendsto_iterate_stochasticValueFunction M hM r P β hβ v

example [DecidableEq S] (D : FiniteDecisionProblem S A) (β : ℝ≥0) (hβ : β < 1) :
    D.valueFunction β hβ =
      stochasticValueFunction (fun s => (↑(D.feasible s) : Set A))
        (fun s => Finset.coe_nonempty.2 (D.feasible_nonempty s)) D.reward
        (fun s a => FinDist.pure (D.transition s a)) β hβ :=
  D.valueFunction_eq_stochasticValueFunction_pure β hβ

/- Regression: an infinite menu with no maximizing action. Every state offers the actions
`a < 0` with reward `a`, so the supremum is never attained, and both rows are uniform. The
operator still contracts. -/
example (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (stochasticBellman (fun _ : Fin 2 => Set.Iio (0 : ℝ)) (fun _ a => a)
      (fun _ _ => FinDist.uniform) β) :=
  stochasticBellman_contractingWith _ (fun _ => ⟨-1, neg_one_lt_zero⟩) _ _ β hβ
