/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.AssetMarket.HedgeResidual
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A least-square hedge with a negative, inadmissible replication-style quote

Three equiprobable physical states, a bond costing one and paying one,
and a stock paying (0,1,2) at price 1/4. The claim pays one only in the
last state. Its admissible quote interval is (0,1/8); no arbitrage holds
in the original market. The least-square hedge has cash −1/6 and stock
1/2, hence cost −1/24. Its centered residual variance is exactly 1/18.
The cost of the variance-minimizing hedge is not an admissible claim quote.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.AssetMarket BigOperators Matrix

namespace MathEconLibTest.HedgeResidual

/-- Physical law, distinct from the admissible state-price vectors. -/
def law : FinDist (Fin 3) := FinDist.uniform

/-- Bond and stock in an incomplete three-state market. -/
def market : Market (Fin 2) (Fin 3) where
  price := ![1, 1 / 4]
  payoff ω a := if a = 0 then 1 else (ω : ℕ)

/-- The missing Arrow claim in the last state. -/
def claim : Fin 3 → ℝ := ![0, 0, 1]

/-- Mean-square hedge coefficients. -/
def hedge : Fin 2 → ℝ := ![-1 / 6, 1 / 2]

/-- Unit cash portfolio. -/
def cash : Fin 2 → ℝ := ![1, 0]

theorem delivery_formula (θ : Fin 2 → ℝ) (ω : Fin 3) :
    market.delivery θ ω = θ 0 + (ω : ℕ) * θ 1 := by
  simp [Market.delivery_apply, market, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem cost_formula (θ : Fin 2 → ℝ) :
    market.cost θ = θ 0 + 1 / 4 * θ 1 := by
  simp [Market.cost_apply, market, dotProduct, Fin.sum_univ_two]

theorem cash_delivery : market.delivery cash = 1 := by
  funext ω
  simp [delivery_formula, cash]

/-- A vector prices the original market iff it matches both bond and stock. -/
theorem statePrice_iff (q : Fin 3 → ℝ) :
    market.IsStatePrice q ↔ q 0 + q 1 + q 2 = 1 ∧ q 1 + 2 * q 2 = 1 / 4 := by
  rw [market.isStatePrice_iff_forall_asset]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    norm_num [market, Matrix.col, dotProduct, Fin.sum_univ_succ] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩ a
    fin_cases a <;> norm_num [market, Matrix.col, dotProduct, Fin.sum_univ_succ] <;> linarith

private theorem claim_price (q : Fin 3 → ℝ) : q ⬝ᵥ claim = q 2 := by
  norm_num [claim, dotProduct, Fin.sum_univ_succ]

/-- Exact arbitrage-free interval, via the native claim-pricing equivalence,
with an explicit positive state-price vector for every interior quote. -/
theorem admissible_quote_iff (r : ℝ) :
    (market.adjoinClaim claim r).NoArbitrage ↔ 0 < r ∧ r < 1 / 8 := by
  rw [market.noArbitrage_adjoinClaim_iff]
  constructor
  · rintro ⟨q, hq, hs, hr⟩
    have he := (statePrice_iff q).1 hs
    rw [claim_price] at hr
    constructor
    · exact hr ▸ hq 2
    · linarith [he.2, hq 1]
  · rintro ⟨h0, h1⟩
    let q : Fin 3 → ℝ := ![3 / 4 + r, 1 / 4 - 2 * r, r]
    refine ⟨q, ?_, (statePrice_iff q).2 ?_, ?_⟩
    · intro ω
      fin_cases ω <;> simp [q] <;> linarith
    · constructor <;> norm_num [q] <;> linarith
    · simp [claim_price, q]

/-- The original market has strictly positive state prices. -/
theorem market_noArbitrage : market.NoArbitrage := by
  rw [market.noArbitrage_iff_exists_pos_isStatePrice]
  have h := (admissible_quote_iff (1 / 16)).2 (by constructor <;> norm_num)
  rw [market.noArbitrage_adjoinClaim_iff] at h
  obtain ⟨q, hp, hq, _⟩ := h
  exact ⟨q, hp, hq⟩

/-- The residual is (1/6, −1/3, 1/6). -/
theorem residual_values : market.hedgeResidual claim hedge = ![1 / 6, -1 / 3, 1 / 6] := by
  funext ω
  fin_cases ω <;> norm_num [Market.hedgeResidual, delivery_formula, claim, hedge]

/-- The residual is orthogonal to every traded payoff. -/
theorem hedge_orthogonal (ξ : Fin 2 → ℝ) :
    law.expect (fun ω ↦ market.hedgeResidual claim hedge ω * market.delivery ξ ω) = 0 := by
  rw [residual_values, FinDist.expect_eq_sum]
  norm_num [law, FinDist.uniform_pmf, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_succ, delivery_formula]
  ring

/-- The native hedge really minimizes residual variance over every portfolio,
including arbitrary short or long holdings. -/
theorem variance_minimum (θ : Fin 2 → ℝ) :
    market.hedgeVariance law claim hedge ≤ market.hedgeVariance law claim θ :=
  market.hedgeVariance_min_of_orthogonal law claim hedge θ cash cash_delivery hedge_orthogonal

/-- The variance at the minimizing hedge is exactly 1/18. -/
theorem variance_value : market.hedgeVariance law claim hedge = 1 / 18 := by
  rw [Market.hedgeVariance, residual_values]
  have hmean : law.expect (![1 / 6, -1 / 3, 1 / 6] : Fin 3 → ℝ) = 0 := by
    norm_num [FinDist.expect_eq_sum, law, FinDist.uniform_pmf, Fintype.card_fin,
      smul_eq_mul, Fin.sum_univ_succ]
  rw [hmean]
  norm_num [FinDist.expect_eq_sum, law, FinDist.uniform_pmf, Fintype.card_fin,
    smul_eq_mul, Fin.sum_univ_succ]

/-- The variance-minimizing (and mean-square minimizing) hedge's cost is
negative, so using it as the claim quote creates an arbitrage. -/
theorem hedge_cost_not_admissible :
    market.cost hedge = -(1 / 24 : ℝ) ∧
      ¬ (market.adjoinClaim claim (market.cost hedge)).NoArbitrage := by
  have hc : market.cost hedge = -(1 / 24 : ℝ) := by norm_num [cost_formula, hedge]
  refine ⟨hc, ?_⟩
  rw [admissible_quote_iff, hc]
  norm_num

end MathEconLibTest.HedgeResidual
