/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import MathEconLibExamples.GameTheory.MatchingPennies
import Mathlib.Tactic.NormNum

/-!
# Shapley operator: controls

* `β = 0`, matching pennies reward, one state: the Shapley operator is the static
  stage saddle payoff `0`, for every continuation table.
* Constant stage payoff `c` at `β = 0`: the operator is constantly `c`.
* Constant reward `c` with a self-loop at general `β`: the operator is
  `v ↦ c + β * v`, and at `β = 1/2`, `c = 3` its fixed point is `6 = 2c`.
* Falsifier: the pure heads/heads profile in matching pennies is not a saddle
  profile — player `1`'s deviation to tails drops its stage payoff from `1` to
  `-1`, below the Shapley value `0`, so the saddle inequality fails there.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory NNReal
open MathEconLibExamples.GameTheory.MatchingPennies

namespace MathEconLibTest.GameTheory.ShapleyOperator

open StrategicGame.ShapleyOperator

/-- Self-loop transitions on one state, independent of the action profile. -/
private noncomputable def stay (_ : Unit) (_ : Fin 2 → Fin 2) : FinDist Unit :=
  FinDist.pure ()

private noncomputable def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma half_lt_one : half < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change (1 / 2 : ℝ) < 1
  norm_num

private lemma row_stay (σ : ∀ _ : Unit, StrategicGame.FiniteMixedStrategy (fun _ ↦ Fin 2))
    (s : Unit) :
    StrategicGame.mixedTransitionRow (A := fun _ _ ↦ Fin 2) stay σ s = FinDist.pure () := by
  rw [StrategicGame.mixedTransitionRow]
  exact FinDist.finMixture_const _ _

private lemma step_apply (P : ∀ s : Unit, (Fin 2 → Fin 2) → FinDist Unit)
    (σ : ∀ _ : Unit, StrategicGame.FiniteMixedStrategy (fun _ ↦ Fin 2))
    (r : ∀ s : Unit, (Fin 2 → Fin 2) → ℝ) (β : ℝ≥0) (v : Unit → ℝ) (s : Unit) :
    StrategicGame.StationaryEvaluation.step P σ r β v s =
      (FinDist.productD (σ s)).expect (r s) + (β : ℝ) *
        (StrategicGame.mixedTransitionRow P σ s).expect v :=
  rfl

/-! ## Constant reward, self-loop -/

private def rConst (c : ℝ) : ∀ _ : Unit, (Fin 2 → Fin 2) → ℝ := fun _ _ ↦ c

private lemma expect_rConst (c : ℝ) (d : FinDist (Fin 2 → Fin 2)) (s : Unit) :
    d.expect (rConst c s) = c :=
  FinDist.expect_const d c

private lemma shapley_const_apply (c : ℝ) (β : ℝ≥0) (v : Unit → ℝ) (s : Unit) :
    shapleyOperator stay (rConst c) β v s = c + (β : ℝ) * v s := by
  cases s
  rw [← step_saddleProfile_eq, step_apply, row_stay, expect_rConst,
    FinDist.expect_pure]

/-- Constant stage payoff control: at `β = 0` a constant reward `c` gives the
constant operator `c`, whatever the continuation table. -/
example (c : ℝ) (v : Unit → ℝ) :
    shapleyOperator stay (rConst c) 0 v = fun _ ↦ c := by
  funext s
  rw [shapley_const_apply]
  simp

/-- One-state self-loop fixed point, computed explicitly: constant reward `3` at
discount `1 / 2` has Shapley value `6 = 2 * 3`. -/
example :
    shapleyValue stay (rConst 3) half half_lt_one = fun _ ↦ 6 := by
  have hT : shapleyOperator stay (rConst 3) half (fun _ ↦ 6) = fun _ ↦ 6 := by
    funext s
    rw [shapley_const_apply]
    change (3 : ℝ) + (1 / 2 : ℝ) * 6 = 6
    norm_num
  exact (eq_shapleyValue_of_shapleyOperator_eq stay (rConst 3) half half_lt_one hT).symm

/-- Composition control: in the constant game every stationary profile evaluates
to the Shapley value, and the no-gain composition bound applies to every `τ`. -/
example (τ : ∀ _ : Unit, StrategicGame.FiniteMixedStrategy (fun _ ↦ Fin 2)) :
    StrategicGame.StationaryEvaluation.value stay τ (rConst 3) half half_lt_one ≤
      shapleyValue stay (rConst 3) half half_lt_one := by
  apply stationary_value_le_shapleyValue_of_step_le stay (rConst 3) half half_lt_one τ
  intro s
  cases s
  have hv : shapleyValue stay (rConst 3) half half_lt_one = fun _ ↦ 6 := by
    have hT : shapleyOperator stay (rConst 3) half (fun _ ↦ 6) = fun _ ↦ 6 := by
      funext t
      rw [shapley_const_apply]
      change (3 : ℝ) + (1 / 2 : ℝ) * 6 = 6
      norm_num
    exact (eq_shapleyValue_of_shapleyOperator_eq stay (rConst 3) half half_lt_one hT).symm
  simp only [step_apply, row_stay]
  rw [expect_rConst, FinDist.expect_pure, hv]
  change (3 : ℝ) + (1 / 2 : ℝ) * 6 ≤ 6
  norm_num

/-! ## Matching pennies at `β = 0` -/

/-- Matching pennies reward on one state: `+1` on agreement, `-1` otherwise. -/
private def rMP : ∀ _ : Unit, (Fin 2 → Fin 2) → ℝ :=
  fun _ a ↦ if a 0 = a 1 then 1 else -1

private lemma mp_stage_payoff (v : Unit → ℝ)
    (σ : StrategicGame.FiniteMixedStrategy (fun _ ↦ Fin 2)) :
    (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0 σ =
      headsBias σ p0 * headsBias σ p1 := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum, sum_action_profile]
  simp [stageGame, rMP, Fin.prod_univ_two, headsBias, p0, p1, heads, tails]
  ring

private lemma mp_uniform_payoff (v : Unit → ℝ) (i : Fin 2) (τ : FinDist (Fin 2)) :
    (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0
      (Function.update uniformProfile i τ) = 0 := by
  fin_cases i <;> simp [mp_stage_payoff, headsBias, uniformProfile, p0, p1]

/-- The uniform profile is a saddle profile of the matching-pennies stage game,
stated as the raw saddle inequalities (the body of `IsStageSaddle`). -/
private lemma mp_uniform_saddle (v : Unit → ℝ) :
    (∀ τ : FinDist (Fin 2),
      (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0
          (Function.update uniformProfile 0 τ) ≤
        (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0 uniformProfile) ∧
    ∀ τ : FinDist (Fin 2),
      (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0 uniformProfile ≤
        (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0
          (Function.update uniformProfile 1 τ) := by
  have hσ : (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0 uniformProfile = 0 := by
    have := mp_uniform_payoff v 0 (uniformProfile 0)
    simpa using this
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [mp_uniform_payoff, hσ]
  · rw [mp_uniform_payoff, hσ]

/-- `β = 0` control: the Shapley operator of the matching-pennies stage game is
the static saddle payoff `0`, for every continuation table. -/
example (v : Unit → ℝ) :
    shapleyOperator stay rMP 0 v = fun _ ↦ 0 := by
  funext s
  cases s
  rw [← finiteExpectedPayoff_eq_shapleyOperator_of_isStageSaddle stay rMP 0 v ()
    (mp_uniform_saddle v)]
  have := mp_uniform_payoff v 0 (uniformProfile 0)
  simpa using this

/-- Falsifier: the pure heads/heads profile is not a saddle profile of matching
pennies. Player `1` deviating to tails drops the stage payoff to `-1`, strictly
below the Shapley value `0`, so the player-`1` saddle inequality fails there. -/
example (v : Unit → ℝ) :
    (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0
        (Function.update (fun _ ↦ FinDist.pure (0 : Fin 2)) 1 (FinDist.pure 1)) = -1 ∧
      ¬ shapleyOperator stay rMP 0 v () ≤
        (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0
          (Function.update (fun _ ↦ FinDist.pure (0 : Fin 2)) 1 (FinDist.pure 1)) := by
  have hpay : (stageGame stay rMP 0 v ()).finiteExpectedPayoff 0
      (Function.update (fun _ ↦ FinDist.pure (0 : Fin 2)) 1 (FinDist.pure 1)) = -1 := by
    rw [mp_stage_payoff]
    simp [headsBias, p0, p1, heads, tails]
  have hval : shapleyOperator stay rMP 0 v () = 0 := by
    have h : shapleyOperator stay rMP 0 v = fun _ ↦ 0 := by
      funext s
      cases s
      rw [← finiteExpectedPayoff_eq_shapleyOperator_of_isStageSaddle stay rMP 0 v ()
        (mp_uniform_saddle v)]
      have := mp_uniform_payoff v 0 (uniformProfile 0)
      simpa using this
    rw [h]
  refine ⟨hpay, ?_⟩
  rw [hpay, hval]
  norm_num

-- Audit the dependencies of the public declarations in CI.
#print axioms StrategicGame.ShapleyOperator.finiteExpectedPayoff_zero_eq_step
#print axioms StrategicGame.ShapleyOperator.finiteExpectedPayoff_eq_shapleyOperator_of_isStageSaddle
#print axioms StrategicGame.ShapleyOperator.exists_saddle_step
#print axioms StrategicGame.ShapleyOperator.shapley_contractingWith
#print axioms StrategicGame.ShapleyOperator.shapleyOperator_shapleyValue
#print axioms StrategicGame.ShapleyOperator.norm_sub_shapleyValue_le
#print axioms StrategicGame.ShapleyOperator.step_saddleStationaryProfile
#print axioms StrategicGame.ShapleyOperator.shapleyValue_eq_stationary_value
#print axioms StrategicGame.ShapleyOperator.stationary_value_le_add_of_step_le
#print axioms StrategicGame.ShapleyOperator.stationary_value_le_add_tsum_of_residual_le

end MathEconLibTest.GameTheory.ShapleyOperator
