/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ConstrainedOccupancy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Budgeted job-search subsidies: a certified optimum that must randomize

A caseworker funds intensive job search for an enrolled searcher (state `0`). Funding
(action `0`) yields benefit one and spends one; not funding (action `1`) yields and spends
nothing. State `1` is outside the program and is never entered from the start. Every state
stays where it is, the discount is one half, and normalized discounted spending may not
exceed one half.

* The occupancy `x* = (1/2, 1/2; 0, 0)` is feasible, and the price `1` with the zero table is
  a complementary dual certificate. So the normalized constrained optimum is exactly `1/2`,
  and the policy read off `x*`, funding with probability one half, attains it among all
  randomized stationary policies that meet the budget (`certified_policy_optimal`).
* **Falsifier.** Every deterministic stationary policy that meets the budget earns exactly
  `0` (`deterministic_value_eq_zero`). The unconstrained fact that some deterministic
  stationary policy is optimal fails under a single resource constraint, and the certificate
  detects the gap of `1/2`.
* **Zero-occupancy states.** Two policies that disagree at the unvisited state have the same
  occupancy (`occupancy_does_not_determine_policy`): occupancy pins a policy down only on
  states of positive occupancy, exactly as `occupancyMeasure_eq_iff` says.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.ConstrainedJobSearch

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal

/-- The program: state `0` enrolled, state `1` outside; action `0` funds search. -/
def program : FiniteMarkovDecisionProblem (Fin 2) (Fin 2) where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨0, Finset.mem_univ _⟩
  reward := fun _ a ↦ if a = 0 then 1 else 0
  transitionProb := fun s _ t ↦ if t = s then 1 else 0
  transitionProb_nonneg := by intro s a t; split_ifs <;> norm_num
  transitionProb_sum := by intro s a; simp

/-- Spending per period: one when search is funded. -/
def spend : Unit → Fin 2 → Fin 2 → ℝ := fun _ _ a ↦ if a = 0 then 1 else 0

/-- Normalized discounted spending may not exceed one half. -/
def budget : Unit → ℝ := fun _ ↦ 1 / 2

/-- The discount factor one half. -/
def β₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩

theorem β₀_coe : (β₀ : ℝ) = 1 / 2 := rfl

theorem β₀_lt_one : β₀ < 1 := by
  rw [← NNReal.coe_lt_coe, β₀_coe]
  norm_num

/-- Everyone starts enrolled. -/
def start : FinDist (Fin 2) := FinDist.pure 0

theorem start_pmf (t : Fin 2) : start.pmf t = if t = 0 then 1 else 0 := by
  rw [start, FinDist.pure_pmf]
  by_cases h : t = 0 <;> simp [h, eq_comm]

/-- The certified occupancy: fund half the time while enrolled. -/
def xstar : Fin 2 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then 1 / 2 else 0

theorem pair_eq (x r : Fin 2 → Fin 2 → ℝ) :
    program.pair x r = x 0 0 * r 0 0 + x 0 1 * r 0 1 + (x 1 0 * r 1 0 + x 1 1 * r 1 1) := by
  simp [FiniteMarkovDecisionProblem.pair, program, Fin.sum_univ_two]

theorem stateMass_eq (x : Fin 2 → Fin 2 → ℝ) (s : Fin 2) :
    program.stateMass x s = x s 0 + x s 1 := by
  simp [FiniteMarkovDecisionProblem.stateMass, program, Fin.sum_univ_two]

theorem flow_eq (x : Fin 2 → Fin 2 → ℝ) (t : Fin 2) :
    (∑ s, ∑ a ∈ program.feasible s, x s a * program.transitionProb s a t) = x t 0 + x t 1 := by
  fin_cases t <;> simp [program, Fin.sum_univ_two]

theorem isOccupancy_xstar : program.IsOccupancy start β₀ xstar := by
  refine ⟨fun s a ↦ ?_, fun s a ha ↦ absurd (Finset.mem_univ a) ha, fun t ↦ ?_⟩
  · simp only [xstar]
    split_ifs <;> norm_num
  · rw [stateMass_eq, flow_eq, start_pmf, β₀_coe]
    fin_cases t <;> norm_num [xstar]

theorem primalFeasible_xstar : program.PrimalFeasible start β₀ spend budget xstar :=
  ⟨isOccupancy_xstar, fun _ ↦ by norm_num [pair_eq, xstar, spend, budget]⟩

/-- Reward and spending coincide, so at price one the Lagrangian reward vanishes. -/
theorem slack_zero (s a : Fin 2) :
    program.slack β₀ spend (fun _ ↦ 1) 0 s a = 0 := by
  rw [FiniteMarkovDecisionProblem.slack_eq]
  simp [program, spend, FiniteMarkovDecisionProblem.expectedContinuation]

theorem dualFeasible : program.DualFeasible β₀ spend (fun _ ↦ 1) 0 :=
  ⟨fun _ ↦ zero_le_one, fun s a _ ↦ (slack_zero s a).ge⟩

theorem complementarySlack : program.ComplementarySlack β₀ spend budget (fun _ ↦ 1) 0 xstar :=
  ⟨fun s a _ ↦ by rw [slack_zero, mul_zero],
    fun _ ↦ by norm_num [pair_eq, xstar, spend, budget]⟩

/-- The normalized constrained optimum over the flow polytope is exactly one half. -/
theorem lp_optimum :
    program.pair xstar program.reward = 1 / 2 ∧
      ∀ x, program.PrimalFeasible start β₀ spend budget x →
        program.pair x program.reward ≤ 1 / 2 := by
  have hval : program.pair xstar program.reward = 1 / 2 := by
    rw [pair_eq]
    norm_num [xstar, program]
  exact ⟨hval, fun x hx ↦ hval ▸ program.pair_le_of_certificate primalFeasible_xstar
    dualFeasible complementarySlack hx⟩

/-- The policy read off `x*`, with any randomization outside the program, meets the budget
and is optimal among randomized stationary policies that meet it; its normalized value is
one half. -/
theorem certified_policy_optimal (f : ∀ s, FinDist (program.Menu s)) :
    (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue
        (program.policyOf xstar isOccupancy_xstar.nonneg f) program.reward β₀ β₀_lt_one) = 1 / 2 ∧
      (∀ k, (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue
        (program.policyOf xstar isOccupancy_xstar.nonneg f) (spend k) β₀ β₀_lt_one) ≤ budget k) ∧
      ∀ π : ∀ s, FinDist (program.Menu s),
        (∀ k, (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue π (spend k) β₀ β₀_lt_one) ≤
          budget k) →
        (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue π program.reward β₀ β₀_lt_one) ≤
          1 / 2 := by
  have hopt := program.policyOf_optimal_of_certificate β₀_lt_one primalFeasible_xstar
    dualFeasible complementarySlack f
  have hval : (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue
      (program.policyOf xstar isOccupancy_xstar.nonneg f) program.reward β₀ β₀_lt_one) = 1 / 2 := by
    rw [← FiniteMarkovDecisionProblem.pair_occupancyMeasure,
      program.occupancyMeasure_policyOf β₀_lt_one isOccupancy_xstar]
    exact lp_optimum.1
  exact ⟨hval, hopt.1, fun π hπ ↦ hval ▸ hopt.2 π hπ⟩

/-- **Falsifier.** Every deterministic stationary policy that meets the budget earns a
normalized value of exactly zero, strictly below the certified optimum `1/2`. -/
theorem deterministic_value_eq_zero (g : ∀ s, program.Menu s)
    (hb : ∀ k, (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue
      (fun s ↦ FinDist.pure (g s)) (spend k) β₀ β₀_lt_one) ≤ budget k) :
    (1 - (β₀ : ℝ)) * start.expect (program.randomizedValue
      (fun s ↦ FinDist.pure (g s)) program.reward β₀ β₀_lt_one) = 0 := by
  set π : ∀ s, FinDist (program.Menu s) := fun s ↦ FinDist.pure (g s)
  set x := program.occupancyMeasure π start β₀ β₀_lt_one
  have hx := program.isOccupancy_occupancyMeasure π start β₀ β₀_lt_one
  have h0 := hx.flow 0
  have h1 := hx.flow 1
  rw [stateMass_eq, flow_eq, start_pmf, β₀_coe] at h0 h1
  norm_num at h0 h1
  have hx10 := hx.nonneg 1 0
  have hx11 := hx.nonneg 1 1
  have hx00 := hx.nonneg 0 0
  have hx01 := hx.nonneg 0 1
  have hz10 : x 1 0 = 0 := by linarith
  -- At the enrolled state a deterministic policy puts all occupancy on one action.
  have hdet : x 0 0 = 0 ∨ x 0 1 = 0 := by
    have hval : ∀ a : Fin 2, x 0 a = (program.stateOccupancy π start β₀ β₀_lt_one).pmf 0 *
        (FinDist.pure (g 0)).pmf ⟨a, Finset.mem_univ a⟩ := fun a ↦ by
      simp only [x, FiniteMarkovDecisionProblem.occupancyMeasure, π]
      exact dite_eq_left_of_eq_true (eq_true (Finset.mem_univ a))
    rw [hval 0, hval 1, FinDist.pure_pmf, FinDist.pure_pmf]
    generalize g 0 = b
    rcases b with ⟨a, ha⟩
    fin_cases a <;> simp [Subtype.ext_iff]
  have hspend := hb ()
  rw [← FiniteMarkovDecisionProblem.pair_occupancyMeasure, pair_eq] at hspend
  rw [← FiniteMarkovDecisionProblem.pair_occupancyMeasure, pair_eq]
  simp only [spend, budget, program] at hspend ⊢
  norm_num at hspend ⊢
  rcases hdet with h | h
  · change x 0 0 + x 1 0 = 0
    linarith
  · change x 0 0 + x 1 0 ≤ 1 / 2 at hspend
    linarith

/-- **Zero-occupancy states.** Two policies that disagree outside the program have the same
occupancy, so occupancy does not determine the policy at zero-occupancy states. -/
theorem occupancy_does_not_determine_policy :
    ∃ π₁ π₂ : ∀ s, FinDist (program.Menu s), π₁ ≠ π₂ ∧
      program.occupancyMeasure π₁ start β₀ β₀_lt_one =
        program.occupancyMeasure π₂ start β₀ β₀_lt_one := by
  let f₁ : ∀ s, FinDist (program.Menu s) := fun _ ↦ FinDist.pure ⟨0, Finset.mem_univ 0⟩
  let f₂ : ∀ s, FinDist (program.Menu s) := fun _ ↦ FinDist.pure ⟨1, Finset.mem_univ 1⟩
  refine ⟨program.policyOf xstar isOccupancy_xstar.nonneg f₁,
    program.policyOf xstar isOccupancy_xstar.nonneg f₂, fun h ↦ ?_, ?_⟩
  · have hzero : ¬ 0 < program.stateMass xstar 1 := by
      rw [stateMass_eq]
      norm_num [xstar]
    have h1 := congrFun h 1
    rw [program.policyOf_of_not_pos xstar _ f₁ hzero,
      program.policyOf_of_not_pos xstar _ f₂ hzero] at h1
    have h2 := congrArg (fun d : FinDist (program.Menu 1) ↦ d.pmf ⟨0, Finset.mem_univ 0⟩) h1
    simp [f₁, f₂, Subtype.ext_iff] at h2
  · rw [program.occupancyMeasure_policyOf β₀_lt_one isOccupancy_xstar,
      program.occupancyMeasure_policyOf β₀_lt_one isOccupancy_xstar]

end MathEconLib.Examples.ConstrainedJobSearch

end

end
