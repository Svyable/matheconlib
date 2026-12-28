/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.FinCases

/-! A three-state market where imposing nonnegativity raises the least variance. -/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

private def law : FinDist (Fin 3) := FinDist.uniform
private def market : Fin 3 → ℝ := ![0, 1, 4]
private def candidate : Fin 3 → ℝ := ![7 / 3, 2 / 3, 0]
private def positiveFactor : Fin 3 → ℝ := ![31 / 12, 1 / 3, 1 / 12]

private theorem market_mean : mean law market = 5 / 3 := by
  change law.expect market = 5 / 3
  norm_num [law, market, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_three,
    smul_eq_mul]

private theorem market_var : cov law market market = 26 / 9 := by
  rw [variance_eq]
  change law.expect (fun w => (market w - mean law market) ^ 2) = _
  rw [market_mean]
  norm_num [law, market, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_three,
    smul_eq_mul]

private theorem market_price : equilibriumPrice law 2 market market = 2 / 9 := by
  change mean law market - 2⁻¹ * cov law market market = _
  rw [market_mean, market_var]
  norm_num

private theorem candidate_mean : law.expect candidate = 1 := by
  norm_num [law, candidate, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_three,
    smul_eq_mul]

private theorem candidate_price :
    law.expect (fun w => candidate w * market w) = equilibriumPrice law 2 market market := by
  rw [market_price]
  norm_num [law, candidate, market, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    Fin.sum_univ_three, smul_eq_mul]

private theorem candidate_var : cov law candidate candidate = 26 / 27 := by
  rw [variance_eq, candidate_mean]
  norm_num [law, candidate, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_three,
    smul_eq_mul]

/-- The unconstrained factor has a negative component. -/
example : affineDensity law 2 market 2 = -1 / 6 := by
  rw [affineDensity, market_mean]
  norm_num [market]

/-- A strictly positive factor still matches both observed prices. -/
example : (∀ i, 0 < positiveFactor i) ∧ law.expect positiveFactor = 1 ∧
    law.expect (fun w => positiveFactor w * market w) = equilibriumPrice law 2 market market := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [positiveFactor]
  · norm_num [law, positiveFactor, FinDist.expect_eq_sum, FinDist.uniform_pmf,
      Fin.sum_univ_three, smul_eq_mul]
  · rw [market_price]
    norm_num [law, positiveFactor, market, FinDist.expect_eq_sum, FinDist.uniform_pmf,
      Fin.sum_univ_three, smul_eq_mul]

/-- The candidate attains the least variance among nonnegative matching
factors, rather than merely furnishing a feasible upper bound. -/
example : IsLeast {v : ℝ | ∃ z : Fin 3 → ℝ, (∀ i, 0 ≤ z i) ∧ law.expect z = 1 ∧
    law.expect (fun w => z w * market w) = equilibriumPrice law 2 market market ∧
    v = cov law z z} (26 / 27) := by
  constructor
  · exact ⟨candidate, fun i => by fin_cases i <;> norm_num [candidate],
      candidate_mean, candidate_price, candidate_var.symm⟩
  · rintro v ⟨z, hn, hz, hp, rfl⟩
    have hsum := hz
    rw [FinDist.expect_eq_sum, Fin.sum_univ_three] at hsum
    norm_num [law, FinDist.uniform_pmf, smul_eq_mul] at hsum
    rw [market_price, FinDist.expect_eq_sum, Fin.sum_univ_three] at hp
    norm_num [law, market, FinDist.uniform_pmf, smul_eq_mul] at hp
    have h₀ : z 0 = 7 / 3 + 3 * z 2 := by linarith
    have h₁ : z 1 = 2 / 3 - 4 * z 2 := by linarith
    rw [variance_eq, hz, FinDist.expect_eq_sum, Fin.sum_univ_three]
    norm_num [law, FinDist.uniform_pmf, smul_eq_mul]
    rw [h₀, h₁]
    nlinarith [hn 2, sq_nonneg (z 2)]

/-- The exact increase over the signed optimum in this market is 13/54. -/
example : cov law candidate candidate -
    cov law (affineDensity law 2 market) (affineDensity law 2 market) = 13 / 54 := by
  rw [candidate_var, affineDensity_variance, market_var]
  norm_num
