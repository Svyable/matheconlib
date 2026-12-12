/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for the finite stochastic Bellman operator. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (β : ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, D.bellman β v s = D.objective β v s a :=
  D.exists_bellman_eq β v s

example (β : ℝ≥0) (v : S → ℝ) :
    D.IsFeasiblePolicy (D.greedyPolicy β v) :=
  D.greedyPolicy_feasible β v

example (β : ℝ≥0) (v : S → ℝ) :
    D.policyOperator (D.greedyPolicy β v) β v = D.bellman β v :=
  D.policyOperator_greedyPolicy β v

example {v w : S → ℝ} (h : ∀ s, v s ≤ w s) (β : ℝ≥0) (s : S) :
    D.bellman β v s ≤ D.bellman β w s :=
  D.bellman_mono h β s

example (β : ℝ≥0) (v : S → ℝ) (c : ℝ) (s : S) :
    D.bellman β (fun t => v t + c) s = D.bellman β v s + (β : ℝ) * c :=
  D.bellman_add_const β v c s

example (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    |D.bellman β v s - D.bellman β w s| ≤ (β : ℝ) * ‖v - w‖ :=
  D.abs_bellman_sub_le β v w s

example (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.bellman β v - D.bellman β w‖ ≤ (β : ℝ) * ‖v - w‖ :=
  D.norm_bellman_sub_le β v w

example (π : S → A) (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.policyOperator π β v - D.policyOperator π β w‖ ≤ (β : ℝ) * ‖v - w‖ :=
  D.norm_policyOperator_sub_le π β v w

example (β : ℝ≥0) (hβ : β < 1) : ContractingWith β (D.bellman β) :=
  D.bellman_contractingWith β hβ

example (β : ℝ≥0) (hβ : β < 1) :
    D.bellman β (D.optimalValue β hβ) = D.optimalValue β hβ :=
  D.bellman_optimalValue β hβ

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖(D.bellman β)^[n] v - D.optimalValue β hβ‖ ≤
      (β : ℝ) ^ n * ‖v - D.optimalValue β hβ‖ :=
  D.norm_iterate_sub_optimalValue_le_pow β hβ v n

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (D.bellman β)^[n] v) Filter.atTop
      (nhds (D.optimalValue β hβ)) :=
  D.tendsto_iterate_optimalValue β hβ v

example (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    D.policyOperator π β (D.policyValue π β hβ) = D.policyValue π β hβ :=
  D.policyOperator_policyValue π β hβ

example {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1)
    (s : S) :
    D.policyValue π β hβ s ≤
      D.policyValue (D.greedyPolicy β (D.policyValue π β hβ)) β hβ s :=
  D.policyValue_le_policyValue_greedy hπ β hβ s

example {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1)
    (s : S) :
    D.policyValue π β hβ s ≤ D.optimalValue β hβ s :=
  D.policyValue_le_optimalValue hπ β hβ s

example (β : ℝ≥0) (hβ : β < 1) :
    ∃ π : S → A, D.IsFeasiblePolicy π ∧
      D.policyValue π β hβ = D.optimalValue β hβ :=
  D.exists_optimal_policy β hβ
