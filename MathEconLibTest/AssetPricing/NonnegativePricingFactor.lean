/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.FinCases

/-! Tied endpoint payoffs and null-state feasibility controls. -/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

private def law : FinDist (Fin 3) := FinDist.uniform
private def market : Fin 3 → ℝ := ![0, 0, 2]

private def endpoint : Fin 3 → ℝ := clippedFactor market (3 / 2) (-1)

private theorem endpoint_matches : NonnegativePricingFactor law market 0 endpoint := by
  refine ⟨fun i _ => le_max_left _ _, ?_, ?_⟩
  · norm_num [law, endpoint, clippedFactor, market, FinDist.expect_eq_sum, FinDist.uniform_pmf,
      Fin.sum_univ_three, smul_eq_mul]
  · norm_num [law, endpoint, clippedFactor, market, FinDist.expect_eq_sum, FinDist.uniform_pmf,
      Fin.sum_univ_three, smul_eq_mul]

/-- At an endpoint the tied minimum-price states are treated uniformly
and the higher-payoff state's factor is zero. -/
example : endpoint 0 = 3 / 2 ∧ endpoint 1 = 3 / 2 ∧ endpoint 2 = 0 := by
  norm_num [endpoint, clippedFactor, market]

/-- The least nonnegative variance is exactly one half at the tied
endpoint, and is attained by the clipped factor. -/
example : IsLeast {v : ℝ | ∃ z, NonnegativePricingFactor law market 0 z ∧ v = cov law z z}
    (1 / 2) := by
  have hvar : cov law endpoint endpoint = 1 / 2 := by
    rw [variance_eq, endpoint_matches.2.1]
    norm_num [law, endpoint, clippedFactor, market, FinDist.expect_eq_sum, FinDist.uniform_pmf,
      Fin.sum_univ_three, smul_eq_mul]
  rw [← hvar]
  exact clippedFactor_isLeast law market 0 (3 / 2) (-1) endpoint_matches

private def lawNull : FinDist Bool := FinDist.pure true
private def marketNull (b : Bool) : ℝ := if b then 3 else -100

/-- The null state cannot extend the feasible pricing interval. -/
example : ¬ ∃ z, NonnegativePricingFactor lawNull marketNull 0 z := by
  intro h
  obtain ⟨l, _, hl, _, hle, _⟩ := (nonnegativePricingFactor_exists_iff lawNull marketNull 0).mp h
  cases l
  · norm_num [lawNull, FinDist.pure_pmf] at hl
  · norm_num [marketNull] at hle

/-- A singleton supported payoff still has an attained optimum by the
general endpoint construction, even if a null state's payoff differs. -/
example : ∃ a b, NonnegativePricingFactor lawNull marketNull 3 (clippedFactor marketNull a b) := by
  apply exists_clippedFactor_of_bracket lawNull marketNull 3
  exact ⟨true, true, by norm_num [lawNull, FinDist.pure_pmf],
    by norm_num [lawNull, FinDist.pure_pmf], by norm_num [marketNull],
    by norm_num [marketNull]⟩
