/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.AssetMarket.BinaryCoupling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Sharp dependence pricing in the native binary marginal market -/

@[expose] public noncomputable section

open MathEconLib.AssetMarket MathEconLib.AssetMarket.BinaryCoupling BigOperators Matrix

namespace MathEconLibTest.BinaryCoupling

/-- The simultaneous-event claim pays only when both marginal events occur. -/
def both : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- With fair marginals, every interior simultaneous-event quote is admissible
and only those quotes are admissible. -/
theorem both_quote_iff (r : ℝ) :
    ((market (1/2) (1/2)).adjoinClaim both r).NoArbitrage ↔ 0 < r ∧ r < 1/2 := by
  rw [admissible_valuation_iff]
  norm_num [lower, upper, value, basePrice, mixedDifference, both]

/-- Both extremal couplings attain their transport values, but neither
extremal quote preserves no arbitrage. -/
theorem transport_endpoints :
    (∀ ω, 0 ≤ coupling (1/2) (1/2) 0 ω) ∧
    (∀ ω, 0 ≤ coupling (1/2) (1/2) (1/2) ω) ∧
    coupling (1/2) (1/2) 0 ⬝ᵥ both = 0 ∧
    coupling (1/2) (1/2) (1/2) ⬝ᵥ both = 1/2 ∧
    ¬ ((market (1/2) (1/2)).adjoinClaim both 0).NoArbitrage ∧
    ¬ ((market (1/2) (1/2)).adjoinClaim both (1/2)).NoArbitrage := by
  rw [coupling_nonneg_iff, coupling_nonneg_iff, coupling_value, coupling_value,
    both_quote_iff, both_quote_iff]
  norm_num [lower, upper, value, basePrice, mixedDifference, both]

/-- Independence fixes one price only by extra modeling choice: a cheaper
and a dearer quote both preserve no arbitrage in the very same market. -/
theorem independence_not_identification :
    value (1/2) (1/2) both ((1/2) * (1/2)) = 1/4 ∧
    ((market (1/2) (1/2)).adjoinClaim both (1/8)).NoArbitrage ∧
    ((market (1/2) (1/2)).adjoinClaim both (3/8)).NoArbitrage := by
  rw [both_quote_iff, both_quote_iff]
  norm_num [value, basePrice, mixedDifference, both]

/-- Actual traded portfolios attain the weak transport dual bounds for
the simultaneous-event claim: zero holdings and the first marginal Arrow. -/
theorem both_hedges :
    (market (1/2) (1/2)).delivery (fun _ ↦ 0) ≤ both ∧
    (market (1/2) (1/2)).cost (fun _ ↦ 0) = 0 ∧
    both ≤ (market (1/2) (1/2)).delivery ![0, 1, 0] ∧
    (market (1/2) (1/2)).cost ![0, 1, 0] = 1/2 := by
  constructor
  · intro ω
    fin_cases ω <;> norm_num [market, Market.delivery_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, both]
  · constructor
    · norm_num [market, Market.cost_apply, dotProduct, Fin.sum_univ_succ]
    · constructor
      · intro ω
        fin_cases ω <;> norm_num [market, Market.delivery_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, both]
      · norm_num [market, Market.cost_apply, dotProduct, Fin.sum_univ_succ]

/-- The sign flips for the complement claim; the same extreme couplings
reverse the ordering of their price. -/
theorem complement_reverses_order :
    value (1/2) (1/2) (![1, 1, 1, 0] : Fin 4 → ℝ) 0 = 1 ∧
    value (1/2) (1/2) (![1, 1, 1, 0] : Fin 4 → ℝ) (1/2) = 1/2 := by
  norm_num [value, basePrice, mixedDifference]

/-- Degenerate marginal boundary is a valid weak coupling but cannot support
strictly positive state prices in the full four-state market. -/
theorem zero_marginal_boundary (r : ℝ) :
    (∀ ω, 0 ≤ coupling 0 (1/2) 0 ω) ∧
    ¬ ((market 0 (1/2)).adjoinClaim both r).NoArbitrage := by
  rw [coupling_nonneg_iff, admissible_valuation_iff]
  constructor
  · norm_num [lower, upper]
  · rintro ⟨t, hl, hu, _⟩
    norm_num [lower, upper] at hl hu
    linarith

end MathEconLibTest.BinaryCoupling
