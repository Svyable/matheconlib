/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ConstrainedDuality
public import MathEconLibExamples.DynamicProgramming.ConstrainedJobSearch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Budgeted job-search subsidies: the exact shadow price of the budget

This continues `ConstrainedJobSearch` with the strong duality of `ConstrainedDuality`.

* **The optimal price is exactly one.** The Lagrangian bound of a nonnegative price `q`
  equals the constrained optimum `1/2` if and only if `q = 1`
  (`lagrangianBound_eq_half_iff`), so the price `1` is the unique minimizer of the Lagrangian
  bound (`optimal_price_eq_one`). Any certificate with optimal dual value has price `1`
  (`price_eq_one_of_dualBound_eq`), read off complementary slackness against `x*`.
* **Feasibility is the exact hypothesis.** With a negative budget no occupancy meets it, the
  Lagrangian bound is unbounded below over nonnegative prices, and no optimal price exists
  (`negative_budget_unbounded`, `negative_budget_no_optimal_price`).
* **Slater is not needed.** With a zero budget no occupancy spends strictly less than the
  budget (`zero_budget_not_slater`), yet optimal prices exist
  (`zero_budget_optimal_price`), because the budget can be met with equality.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.ConstrainedJobSearch

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal

/-- Bellman slack of the Lagrangian problem at the enrolled state when search is funded. -/
theorem slack_enrolled_fund (p : Unit → ℝ) (v : Fin 2 → ℝ) :
    program.slack β₀ spend p v 0 0 = v 0 / 2 - 1 + p () := by
  rw [FiniteMarkovDecisionProblem.slack_eq]
  simp [program, spend, FiniteMarkovDecisionProblem.expectedContinuation, β₀_coe]
  ring

/-- Bellman slack of the Lagrangian problem at the enrolled state when search is not
funded. -/
theorem slack_enrolled_idle (p : Unit → ℝ) (v : Fin 2 → ℝ) :
    program.slack β₀ spend p v 0 1 = v 0 / 2 := by
  rw [FiniteMarkovDecisionProblem.slack_eq]
  simp [program, spend, FiniteMarkovDecisionProblem.expectedContinuation, β₀_coe]
  ring

/-- **Any optimal certificate prices the budget at one.** A dual certificate whose dual
value equals the constrained optimum `1/2` is complementary to `x*`, and the two Bellman
slacks at the enrolled state then force price `1` (and value `0` there). -/
theorem price_eq_one_of_dualBound_eq {p : Unit → ℝ} {v : Fin 2 → ℝ}
    (hd : program.DualFeasible β₀ spend p v)
    (h : FiniteMarkovDecisionProblem.dualBound start β₀ budget p v = 1 / 2) : p () = 1 := by
  have hcs := (program.pair_eq_dualBound_iff primalFeasible_xstar hd).1
    (lp_optimum.1.trans h.symm)
  have h0 := hcs.1 0 0 (Finset.mem_univ _)
  have h1 := hcs.1 0 1 (Finset.mem_univ _)
  rw [slack_enrolled_fund] at h0
  rw [slack_enrolled_idle] at h1
  norm_num [xstar] at h0 h1
  linarith

/-- The Lagrangian bound at price one is the constrained optimum `1/2`. -/
theorem lagrangianBound_one :
    program.lagrangianBound start β₀ β₀_lt_one spend budget (fun _ ↦ 1) = 1 / 2 := by
  have hup := program.lagrangianBound_le_dualBound (ν := start) (b := budget) β₀_lt_one
    dualFeasible
  have hdual : FiniteMarkovDecisionProblem.dualBound start β₀ budget (fun _ ↦ 1) 0 = 1 / 2 := by
    simp [FiniteMarkovDecisionProblem.dualBound, budget, FinDist.expect_eq_sum]
  have hlow := program.pair_le_lagrangianBound β₀_lt_one (p := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) primalFeasible_xstar
  rw [lp_optimum.1] at hlow
  linarith

/-- Every nonnegative price has Lagrangian bound at least the constrained optimum. -/
theorem half_le_lagrangianBound {q : Unit → ℝ} (hq : ∀ k, 0 ≤ q k) :
    1 / 2 ≤ program.lagrangianBound start β₀ β₀_lt_one spend budget q := by
  have := program.pair_le_lagrangianBound β₀_lt_one hq primalFeasible_xstar
  rwa [lp_optimum.1] at this

/-- **The exact optimal price.** A nonnegative price attains the constrained optimum in the
Lagrangian bound exactly when it is one. -/
theorem lagrangianBound_eq_half_iff {q : Unit → ℝ} (hq : ∀ k, 0 ≤ q k) :
    program.lagrangianBound start β₀ β₀_lt_one spend budget q = 1 / 2 ↔ q () = 1 := by
  constructor
  · intro h
    exact price_eq_one_of_dualBound_eq
      (program.dualFeasible_lagrangian_optimalValue β₀ β₀_lt_one spend hq) h
  · intro h
    have hq1 : q = fun _ ↦ 1 := funext fun u ↦ by cases u; exact h
    subst hq1
    exact lagrangianBound_one

/-- **The optimal price is unique and equal to one.** -/
theorem optimal_price_eq_one {p : Unit → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hmin : ∀ q : Unit → ℝ, (∀ k, 0 ≤ q k) →
      program.lagrangianBound start β₀ β₀_lt_one spend budget p ≤
        program.lagrangianBound start β₀ β₀_lt_one spend budget q) :
    p () = 1 := by
  have h1 := hmin (fun _ ↦ 1) fun _ ↦ zero_le_one
  rw [lagrangianBound_one] at h1
  have h2 := half_le_lagrangianBound hp
  exact (lagrangianBound_eq_half_iff hp).1 (le_antisymm h1 h2)

/-- Spending is the occupancy of funding. -/
theorem pair_spend (x : Fin 2 → Fin 2 → ℝ) : program.pair x (spend ()) = x 0 0 + x 1 0 := by
  rw [pair_eq]
  norm_num [spend]

/-- **Falsifier, infeasible budget.** No occupancy meets a negative budget, so the
Lagrangian bound is unbounded below over nonnegative prices. -/
theorem negative_budget_unbounded (M : ℝ) :
    ∃ q : Unit → ℝ, (∀ k, 0 ≤ q k) ∧
      program.lagrangianBound start β₀ β₀_lt_one spend (fun _ ↦ -1) q < M := by
  refine (program.not_feasible_iff_unbounded β₀_lt_one).1 ?_ M
  rintro ⟨x, hx, hb⟩
  have h : x 0 0 + x 1 0 ≤ -1 := by
    have h' := hb ()
    rwa [pair_spend] at h'
  linarith [hx.nonneg 0 0, hx.nonneg 1 0]

/-- With a negative budget no optimal price exists. -/
theorem negative_budget_no_optimal_price :
    ¬ ∃ p : Unit → ℝ, (∀ k, 0 ≤ p k) ∧ ∀ q : Unit → ℝ, (∀ k, 0 ≤ q k) →
      program.lagrangianBound start β₀ β₀_lt_one spend (fun _ ↦ -1) p ≤
        program.lagrangianBound start β₀ β₀_lt_one spend (fun _ ↦ -1) q := by
  rintro ⟨p, -, hmin⟩
  obtain ⟨q, hq, hlt⟩ := negative_budget_unbounded
    (program.lagrangianBound start β₀ β₀_lt_one spend (fun _ ↦ -1) p)
  exact absurd (hmin q hq) (not_le.2 hlt)

/-- The occupancy of never funding search. -/
def xidle : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 ∧ a = 1 then 1 else 0

theorem isOccupancy_xidle : program.IsOccupancy start β₀ xidle := by
  refine ⟨fun s a ↦ ?_, fun s a ha ↦ absurd (Finset.mem_univ a) ha, fun t ↦ ?_⟩
  · simp only [xidle]
    split_ifs <;> norm_num
  · rw [stateMass_eq, flow_eq, start_pmf, β₀_coe]
    fin_cases t <;> norm_num [xidle]

/-- **Slater fails at a zero budget.** No occupancy spends strictly less than zero. -/
theorem zero_budget_not_slater :
    ¬ ∃ x, program.IsOccupancy start β₀ x ∧ program.pair x (spend ()) < 0 := by
  rintro ⟨x, hx, h⟩
  rw [pair_spend] at h
  linarith [hx.nonneg 0 0, hx.nonneg 1 0]

/-- **Strong duality without Slater.** At a zero budget optimal prices still exist, because
never funding search meets the budget with equality. -/
theorem zero_budget_optimal_price :
    ∃ p : Unit → ℝ, (∀ k, 0 ≤ p k) ∧ ∀ q : Unit → ℝ, (∀ k, 0 ≤ q k) →
      program.lagrangianBound start β₀ β₀_lt_one spend (fun _ ↦ 0) p ≤
        program.lagrangianBound start β₀ β₀_lt_one spend (fun _ ↦ 0) q := by
  obtain ⟨p, hp, hmin, -⟩ := program.exists_optimal_prices (ν := start) β₀_lt_one (c := spend)
    (b := fun _ ↦ 0)
    ⟨xidle, isOccupancy_xidle, fun k ↦ by cases k; rw [pair_spend]; norm_num [xidle]⟩
  exact ⟨p, hp, hmin⟩

end MathEconLib.Examples.ConstrainedJobSearch

end

end
