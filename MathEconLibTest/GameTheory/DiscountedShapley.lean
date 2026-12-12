/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.GameTheory.Strategic.DiscountedShapley
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Action-dependent matching pennies -/

noncomputable section

namespace MathEconLib.GameTheory.StrategicGame
open MathEconLib.Probability
open scoped BigOperators

private def testRows (s : Bool) (a : Fin 2 → Fin 2) : FinDist Bool :=
  FinDist.pure (s || decide (a 0 ≠ a 1))

private def testReward (s : Bool) (a : Fin 2 → Fin 2) : ℝ :=
  if s then 1 else if a 0 = a 1 then 1 else -1

private def testValue (s : Bool) : ℝ := if s then 2 else 2/3

private def fair : Fin 2 → FinDist (Fin 2) := fun _ => FinDist.uniform

private theorem test_active_payoff (σ : Fin 2 → FinDist (Fin 2)) :
    (continuationGame testRows testReward (1/2) testValue false).finiteExpectedPayoff 0 σ =
    (4/3 : ℝ) * (σ 0 0 * σ 1 0 + σ 0 1 * σ 1 1) := by
  rw [finiteExpectedPayoff_eq_sum, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, Fin.prod_univ_two, finTwoArrowEquiv,
    continuationGame, testRows, testReward, testValue, FinDist.expect_pure]
  ring

private theorem fair_left_payoff (τ : FinDist (Fin 2)) :
    (continuationGame testRows testReward (1/2) testValue false).finiteExpectedPayoff 0
      (Function.update fair 1 τ) = 2/3 := by
  rw [test_active_payoff]
  have h : τ 0 + τ 1 = 1 := τ.sum_pmf_two
  norm_num [fair]
  linarith only [h]

private theorem fair_right_payoff (τ : FinDist (Fin 2)) :
    (continuationGame testRows testReward (1/2) testValue false).finiteExpectedPayoff 0
      (Function.update fair 0 τ) = 2/3 := by
  rw [test_active_payoff]
  have h : τ 0 + τ 1 = 1 := τ.sum_pmf_two
  norm_num [fair]
  linarith only [h]

private theorem fair_payoff :
    (continuationGame testRows testReward (1/2) testValue false).finiteExpectedPayoff 0 fair =
      2/3 := by
  rw [test_active_payoff]
  norm_num [fair]

private theorem absorbing_payoff (σ : Fin 2 → FinDist (Fin 2)) :
    (continuationGame testRows testReward (1/2) testValue true).finiteExpectedPayoff 0 σ = 2 := by
  unfold finiteExpectedPayoff
  rw [show (continuationGame testRows testReward (1/2) testValue true).payoff 0 =
      (fun _ => (2 : ℝ)) by
    funext a
    norm_num [continuationGame, testRows, testReward, testValue, FinDist.expect_pure]]
  exact FinDist.expect_const _ _

/-- Agreement earns one and stays active. Disagreement earns minus one and
moves to the absorbing state, which earns one every turn. -/
theorem stochastic_matching_pennies_fixed :
    shapley testRows testReward (1/2) testValue = testValue := by
  funext s
  cases s
  · unfold shapley
    rw [iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint
        (continuationGame testRows testReward (1/2) testValue false) (σ := fair)]
    · exact fair_payoff
    · intro τ
      rw [fair_right_payoff, fair_payoff]
    · intro τ
      rw [fair_left_payoff, fair_payoff]
  · unfold shapley
    rw [iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint
        (continuationGame testRows testReward (1/2) testValue true) (σ := fair)]
    · exact absorbing_payoff _
    · intro τ
      simp only [absorbing_payoff, le_refl]
    · intro τ
      simp only [absorbing_payoff, le_refl]

/-- The fixed-point theorem certifies this exact pair as the only recursive value. -/
theorem stochastic_matching_pennies_value :
    ∀ v : Bool → ℝ, shapley testRows testReward (1/2) v = v ↔
      v false = 2/3 ∧ v true = 2 := by
  intro v
  have hc := shapley_contractingWith testRows testReward (1/2) (by norm_num)
  constructor
  · intro hv
    have e : v = testValue :=
      (hc.fixedPoint_unique hv).trans (hc.fixedPoint_unique stochastic_matching_pennies_fixed).symm
    subst v
    exact ⟨rfl, rfl⟩
  · intro h
    have e : v = testValue := by
      funext s
      cases s
      · exact h.1
      · exact h.2
    subst v
    exact stochastic_matching_pennies_fixed

/-- The same values govern the infinite payoff, not just the recursive equation. -/
theorem stochastic_matching_pennies_payoff_value (v : Bool → ℝ) :
    HasStationaryValue testRows testReward (1/2) v ↔
      v false = 2/3 ∧ v true = 2 := by
  obtain ⟨w, hw, _⟩ := existsUnique_shapley_certified_value testRows testReward (1/2) (by norm_num)
  have ew : w = testValue := by
    have hw' := (stochastic_matching_pennies_value w).mp hw.1
    funext s
    cases s
    · exact hw'.1
    · exact hw'.2
  have ht : HasStationaryValue testRows testReward (1/2) testValue := ew ▸ hw.2
  obtain ⟨x, _, hx⟩ := existsUnique_discountedGameValue testRows testReward (1/2) (by norm_num)
  constructor
  · intro hv
    have e : v = testValue := (hx v hv).trans (hx testValue ht).symm
    rw [e]
    exact ⟨rfl, rfl⟩
  · intro h
    have e : v = testValue := by
      funext s
      cases s
      · exact h.1
      · exact h.2
    rwa [e]

#print axioms stochastic_matching_pennies_payoff_value
#print axioms stochastic_matching_pennies_value
end MathEconLib.GameTheory.StrategicGame
