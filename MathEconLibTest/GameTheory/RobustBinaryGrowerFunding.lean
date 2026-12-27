/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-! Regression controls for unrestricted joint - law ambiguity. -/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Examples.ForecastFunding.Chance
open GrowerChance GrowerRobust

example (a : Bool → Bool → ℝ) (ha : ∀ s, Feasible 0 (a s)) :
    ∃ J, Admissible (1 / 4) (by norm_num) (by norm_num) (1 / 3) J ∧
      deterministic J a ≤ 5 / 12 := by
  obtain ⟨J, hJ, h⟩ := deterministic_robust_upper (1 / 4) (by norm_num) (by norm_num)
    (1 / 3) (by norm_num) 0 (by norm_num) a ha
  exact ⟨J, hJ, by norm_num at h ⊢; exact h⟩

example (J : FinDist (Bool × Bool))
    (hJ : Admissible (1 / 4) (by norm_num) (by norm_num) (1 / 3) J) :
    5 / 12 ≤ deterministic J (targetAllocation 0) := by
  have h := follow_robust (1 / 4) (by norm_num) (by norm_num) (1 / 3) 0
    (by norm_num) J hJ
  norm_num at h ⊢
  exact h

example (J : FinDist (Bool × Bool)) :
    randomized J (fun _ => growerPrior) (fun _ b => targetAllocation 0 b) = 1 / 2 :=
  fair_randomized J 0 (by norm_num)

example (ρ : Bool → FinDist Bool) (a : Bool → Bool → Bool → ℝ)
    (ha : ∀ s b, Feasible 0 (a s b)) :
    ∃ J, Admissible (1 / 4) (by norm_num) (by norm_num) (1 / 3) J ∧
      randomized J ρ a ≤ 1 / 2 := by
  obtain ⟨J, hJ, h⟩ := randomized_robust_upper (1 / 4) (by norm_num) (by norm_num)
    (1 / 3) (by norm_num) 0 (by norm_num) ρ a ha
  exact ⟨J, hJ, by norm_num at h ⊢; exact h⟩

example (J : FinDist (Bool × Bool)) : deterministic J (targetAllocation 1) = 1 :=
  full_funding J

example (J : FinDist (Bool × Bool))
    (h : J.pmf (true, false) + J.pmf (true, true) = 1 / 2) :
    deterministic J (fun _ => targetAllocation 0 true) = 1 / 2 :=
  fixed_prior_constant J 0 (by norm_num) h
