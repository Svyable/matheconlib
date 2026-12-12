/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.WelfareScoring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A two-agent prediction market with opposite beliefs

Two agents with equal welfare weight hold opposite certain beliefs about a binary outcome:
agent `0` is sure of outcome `0` and agent `1` is sure of outcome `1`. The pooled belief is the
fair coin, and the bridge theorem certifies it as a Pareto optimal report for the agents'
expected Brier utilities: no report can weakly raise both agents' expected scores while
strictly raising one.
-/

@[expose] public section

namespace MathEconLibExamples.WelfareScoring

open MathEconLib.Probability MathEconLib.WelfareScoring

/-- Agent `i` is certain that outcome `i` occurs. -/
noncomputable def beliefs : Fin 2 → FinDist (Fin 2) :=
  fun i ↦ FinDist.pure i

/-- Equal welfare weights sum to one. -/
theorem weights_sum : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by
  norm_num [Fin.sum_univ_two]

/-- The pooled belief of the two opposite certain beliefs is the fair coin. -/
theorem pooled_pmf (a : Fin 2) :
    (pooledBelief (fun _ ↦ 1 / 2) beliefs (fun _ ↦ by norm_num) weights_sum).pmf a =
      1 / 2 := by
  rw [pooledBelief_pmf]
  fin_cases a <;> simp [beliefs, Fin.sum_univ_two, FinDist.pure_pmf]

/-- The fair-coin pooled report is Pareto optimal for the two agents' expected Brier
utilities. -/
theorem pooled_isParetoOptimal :
    IsParetoOptimal Set.univ (fun i q ↦ expectedBrier (beliefs i) q)
      (pooledBelief (fun _ ↦ 1 / 2) beliefs (fun _ ↦ by norm_num) weights_sum) :=
  pooledBelief_isParetoOptimal (w := fun _ ↦ (1 / 2 : ℝ)) (p := beliefs)
    (fun _ ↦ by norm_num) weights_sum

/-- No report earns more equal-weighted expected Brier reward than the pooled report. -/
theorem weighted_expectedBrier_le_pooled_example (q : FinDist (Fin 2)) :
    ∑ i, (1 / 2 : ℝ) * expectedBrier (beliefs i) q ≤
      ∑ i, (1 / 2 : ℝ) * expectedBrier (beliefs i)
        (pooledBelief (fun _ ↦ 1 / 2) beliefs (fun _ ↦ by norm_num) weights_sum) :=
  weighted_expectedBrier_le_pooled (w := fun _ ↦ (1 / 2 : ℝ)) (p := beliefs)
    (fun _ ↦ by norm_num) weights_sum q

end MathEconLibExamples.WelfareScoring
