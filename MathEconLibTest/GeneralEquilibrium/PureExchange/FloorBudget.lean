/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.GeneralEquilibrium.PureExchange.UnboundedDemand
import Mathlib.Tactic.FinCases

/-! # Endogenous budget bounds and the missing price-floor hypothesis -/

set_option linter.privateModule false

open scoped BigOperators
open MathEconLib.RevealedPreference MathEconLib.GeneralEquilibrium.PureExchange
open MathEconLib.GeneralEquilibrium.PureExchange.Internal
open MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear

example : fullBudget (1 : Bundle 2) (![1 / 4, 3 / 4] : Bundle 2) =
    cappedBudget 1 (fun _ => 4) (![1 / 4, 3 / 4] : Bundle 2) := by
  have hp : (![1 / 4, 3 / 4] : Bundle 2) ∈ floorPrices (1 / 4) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num
  have h := fullBudget_eq_cappedBudget_of_floor (W := 1) (by norm_num) hp
    (e := (1 : Bundle 2)) (fun k => by simp)
  norm_num at h
  exact h

example : ∃ (p : Bundle 2) (x : Orthant 2), p ∈ priceSimplex ∧
    (∀ k, 0 < p k) ∧ x ∈ demand sumPreference (1 : Bundle 2) p ∧ 100 < x.val 0 :=
  no_uniform_fullDemand_bound 100

-- Equality is possible in the abstract floor auction bound (the lower
-- bound on total excess is a supplied scalar, not a physical resource law).
example : (1 - (2 : ℝ) * (1 / 4)) * (1 : ℝ) ≤ (1 / 4) * 2 := by
  let p : Bundle 2 := ![3 / 4, 1 / 4]
  let z : Bundle 2 := ![1, -3]
  have ha : ∀ q ∈ floorPrices (1 / 4), dot q z ≤ dot p z := by
    intro q hq
    have hsum := hq.1.2
    have hq1 := hq.2 (1 : Fin 2)
    simp [Fin.sum_univ_succ] at hsum
    simp [p, z, dot, dotProduct, Fin.sum_univ_succ]
    linarith
  have h := floor_auction_excess_bound (p := p) (z := z) (δ := 1 / 4)
    (E := 2) (by norm_num) (by norm_num)
    (by norm_num [p, z, dot, dotProduct, Fin.sum_univ_succ])
    (by norm_num [z, Fin.sum_univ_succ]) ha (0 : Fin 2)
  simpa [z] using h
