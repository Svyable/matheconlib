/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! Public umbrella controls for chance-constrained forecast funding. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.ForecastFunding
  MathEconLib.Examples.ForecastFunding.Chance
open scoped BigOperators

namespace MathEconLibTest.GameTheory.ChanceForecastFunding

example {Ω S T A : Type*} [Fintype Ω] [Fintype S] [Fintype T]
    (prior : FinDist Ω) (P : Ω → FinDist S) (K : S → FinDist T)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty) :
    optimalSuccess prior (fun ω => FinDist.finMixture (P ω) K) success M hM ≤
      optimalSuccess prior P success M hM :=
  optimal_garbling_le prior P K success hM

example {Ω S A : Type*} [Fintype Ω] [Fintype S]
    (prior : FinDist Ω) (P : Ω → FinDist S) (success : Ω → A → Prop)
    {M : Finset A} (hM : M.Nonempty) (ε : ℝ) :
    (∃ ρ : S → FinDist M, 1 - ε ≤ randomizedSuccess prior P success ρ (fun _ b => b.val)) ↔
      1 - ε ≤ optimalSuccess prior P success M hM :=
  chance_iff prior P success hM ε

private noncomputable def silentForecast : Bool → FinDist Bool :=
  fun _ => FinDist.pure false

private def onlyFalse (ω : Bool) (_ : Unit) : Prop := ω = false

private def oneMenu : Finset Unit := {()}

-- Without full prior support, probability one need not cover every state
-- logically consistent with a report.
example :
    optimalSuccess (FinDist.pure false) silentForecast onlyFalse oneMenu (by simp [oneMenu]) = 1 ∧
      ¬ Guarantees (fun C _ => ∃ a ∈ oneMenu, ∀ ω ∈ C, onlyFalse ω a) silentForecast 0 := by
  constructor
  · simp [optimalSuccess, score, silentForecast, onlyFalse, oneMenu]
  · intro h
    obtain ⟨a, _, hs⟩ := h false
    have ht : true ∈ cell silentForecast false := by
      simp [cell, silentForecast]
    exact (by decide : true ≠ false) (hs true ht)

-- The empty report still admits a baseline feasible allocation, and the
-- exact support-to-guarantee bridge accounts for it.
example :
    optimalSuccess GrowerChance.growerPrior silentForecast (fun (_ : Bool) (_ : Unit) => True)
      oneMenu (by simp [oneMenu]) = 1 ↔
    Guarantees (fun C _ => ∃ a ∈ oneMenu, ∀ ω ∈ C, (fun (_ : Bool) (_ : Unit) => True) ω a)
      silentForecast 0 := by
  apply optimal_eq_one_iff_guarantees
  · intro i
    rw [GrowerChance.growerPrior_pmf]
    norm_num
  · intro C
    rfl

-- A report with an empty baseline menu has no feasible allocation even
-- if it is impossible under every state.
example : ¬ ∃ a ∈ (∅ : Finset Unit), ∀ ω ∈ (∅ : Set Bool), onlyFalse ω a := by simp

open GrowerChance

example : IsLeast {g : ℝ | 0 ≤ g ∧ g ≤ 1 ∧ ChanceFeasible (1 / 10)
    (by norm_num) (by norm_num) g (1 / 10)} 0 := by
  simpa using minimum_grant (1 / 10) (by norm_num) (by norm_num) (1 / 10) (by norm_num)

example : IsLeast {g : ℝ | 0 ≤ g ∧ g ≤ 1 ∧ ChanceFeasible (1 / 10)
    (by norm_num) (by norm_num) g (1 / 20)} 1 := by
  have h := minimum_grant (1 / 10) (by norm_num) (by norm_num) (1 / 20) (by norm_num)
  rw [ite_eq_right (show ¬ (1 / 10 : ℝ) ≤ 1 / 20 by norm_num)] at h
  exact h

example : ChanceFeasible 0 (by norm_num) (by norm_num) 0 0 ↔
    Guarantees Growers.covers
      (symmetricForecast 0 (by norm_num) (by norm_num)) 0 :=
  zero_risk_iff_guarantees 0 (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)

end MathEconLibTest.GameTheory.ChanceForecastFunding
