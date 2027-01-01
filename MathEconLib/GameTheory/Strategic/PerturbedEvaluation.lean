/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.PerformanceDifference

/-!
# Perturbed evaluations: every residual corner is an evaluation

Fix a stationary profile `σ` and a reward `R`. For a state table `d`, write
`v_d` for the evaluation of the perturbed reward `R - d`, where `d` is lifted
as an action-independent state reward. This file proves the residual
computation at the heart of the evaluator-resolvent twist:

*the Bellman residual of `v_d` under `R`'s own step operator is exactly `d`.*

No smallness hypothesis on `d` is needed: `v_d` solves the perturbed
recursion, and one period under `R` differs from one period under `R - d` by
exactly the action-independent table `d`, whose expectation is itself.
Consequently the whole residual box `{d : |d| ≤ ε}` is traced out inside the
evaluator's own range, by genuine evaluations of nearby rewards — the
sign corners of the resolvent's worst pairwise comparison are not merely
abstract residual perturbations. The transported-series form of the price,
`value_sub_perturbedReward`, is the performance-difference identity of
`PerformanceDifference` read through this residual computation. The
Green-matrix form of that series and the pairwise attainment statement over
the perturbed class belong to the evaluator-resolvent client; this file
supplies the residual computation they rest on.

## Main declarations

* `perturbedReward`: the reward `R - d` with `d` action-independent.
* `step_perturbedReward`: one period under `R - d` is one period under `R`,
  less `d`.
* `residual_perturbedReward`: the residual of the perturbed evaluation is
  the perturbation.
* `IsPerturbedEvaluation`, `residual_of_isPerturbedEvaluation`: the perturbed
  class and its residual characterization.
* `value_sub_perturbedReward`: the value gap is the transported series of
  `d` itself.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal Filter

namespace MathEconLib.GameTheory.StrategicGame.StationaryEvaluation

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- The reward `R` perturbed by a state table `d`, with `d` lifted as an
action-independent state reward: at state `s`, every joint action pays
`R s a - d s`. -/
def perturbedReward (R : ∀ s, (∀ i, A s i) → ℝ) (d : S → ℝ) :
    ∀ s, (∀ i, A s i) → ℝ :=
  fun s a ↦ R s a - d s

variable (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
variable (R : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0)

/-- One period of play under the perturbed reward `R - d` is one period under
`R`, less the perturbation: the perturbation is action-independent, so its
expectation under the profile's action law is itself. -/
theorem step_perturbedReward (d : S → ℝ) (w : S → ℝ) (s : S) :
    step P σ (perturbedReward R d) β w s = step P σ R β w s - d s := by
  have h : (FinDist.productD (σ s)).expect (perturbedReward R d s) =
      (FinDist.productD (σ s)).expect (R s) - d s := by
    have hfun : (FinDist.productD (σ s)).expect (perturbedReward R d s) =
        (FinDist.productD (σ s)).expect (fun a ↦ R s a - d s) := rfl
    rw [hfun, FinDist.expect_sub, FinDist.expect_const]
  simp only [step, h]
  ring

/-- **The residual of a perturbed evaluation is the perturbation.** The
evaluation of `R - d`, read under `R`'s own step operator, has Bellman
residual exactly `d` — for every table `d`, with no smallness hypothesis. -/
theorem residual_perturbedReward (hβ : β < 1) (d : S → ℝ) :
    residual P σ R β (value P σ (perturbedReward R d) β hβ) = d := by
  funext s
  have h1 := step_perturbedReward P σ R β d
    (value P σ (perturbedReward R d) β hβ) s
  have h2 := congrFun (step_value P σ (perturbedReward R d) β hβ) s
  change step P σ R β (value P σ (perturbedReward R d) β hβ) s
      - value P σ (perturbedReward R d) β hβ s = d s
  linarith

/-- A table is a perturbed evaluation of `R` at level `ε` if it is the
evaluation of `R - d` for some table `d` in the box `|d| ≤ ε`. -/
def IsPerturbedEvaluation (hβ : β < 1) (ε : S → ℝ) (v : S → ℝ) : Prop :=
  ∃ d : S → ℝ, (∀ s, |d s| ≤ ε s) ∧ v = value P σ (perturbedReward R d) β hβ

/-- Every perturbed evaluation has its own perturbation as its Bellman
residual under `R`: the residual box is traced out inside the evaluator's
range, by genuine evaluations of nearby rewards. -/
theorem residual_of_isPerturbedEvaluation (hβ : β < 1) {ε : S → ℝ} {v : S → ℝ}
    (hv : IsPerturbedEvaluation P σ R β hβ ε v) :
    ∃ d : S → ℝ, (∀ s, |d s| ≤ ε s) ∧ residual P σ R β v = d := by
  obtain ⟨d, hd, rfl⟩ := hv
  exact ⟨d, hd, residual_perturbedReward P σ R β hβ d⟩

/-- **The price of a perturbed evaluation, in transported-series form.** The
gap between the value of `R` and the evaluation of `R - d` is the discounted
transport series of `d` itself: the performance-difference identity
`value_sub_eq_tsum`, read through `residual_perturbedReward`. -/
theorem value_sub_perturbedReward (hβ : β < 1) (d : S → ℝ) (s : S) :
    value P σ R β hβ s - value P σ (perturbedReward R d) β hβ s =
      ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] d s := by
  rw [value_sub_eq_tsum P σ R β hβ (value P σ (perturbedReward R d) β hβ) s,
    residual_perturbedReward P σ R β hβ d]

end MathEconLib.GameTheory.StrategicGame.StationaryEvaluation
