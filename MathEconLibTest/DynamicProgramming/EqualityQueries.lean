/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.DynamicProgramming.EqualityQueries
import Mathlib.Tactic

/-! Three-state diagnostic prices distinguish global density sorting from
the exact optimum with free final inference. -/

@[expose] public noncomputable section
namespace MathEconLibTest.EqualityQueries

open MathEconLibExamples.EqualityQueries MathEconLib.Probability

/-- Unnormalized positive state weights (1,1,2). -/
def weights (i : Fin 3) : ℝ := if i = 2 then 2 else 1

/-- Distinct query prices (1,2,3). -/
def prices (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then 2 else 3

/-- The classical density rule is valid for the queried states but not
for choosing the globally inferred state. -/
theorem density_shortcut_fails :
    weights 2 / prices 2 ≤ weights 0 / prices 0 ∧
    weights 1 / prices 1 ≤ weights 2 / prices 2 ∧
    weightedCost weights prices 1 [0, 2] = 13 ∧
    weightedCost weights prices 2 [0, 1] = 10 := by
  norm_num [weights, prices, weightedCost]

/-- The three explicit unordered pair tariffs. -/
theorem exact_tariffs :
    lowerCost weights prices 0 [1, 2] = 16 ∧
    lowerCost weights prices 1 [0, 2] = 13 ∧
    lowerCost weights prices 2 [0, 1] = 10 := by
  norm_num [weights, prices, lowerCost, min_def]

private theorem fixture_perm (j : Fin 3) :
    (match j.val with
      | 0 => ([1, 2] : List (Fin 3))
      | 1 => [0, 2]
      | _ => [0, 1]).Perm (Finset.univ.erase j).toList := by
  fin_cases j
  · change ([1, 2] : List (Fin 3)).Perm (Finset.univ.erase 0).toList
    have hs : ([1, 2] : List (Fin 3)).toFinset = Finset.univ.erase 0 := by decide
    rw [← hs]
    exact (List.toFinset_toList (by decide)).symm
  · change ([0, 2] : List (Fin 3)).Perm (Finset.univ.erase 1).toList
    have hs : ([0, 2] : List (Fin 3)).toFinset = Finset.univ.erase 1 := by decide
    rw [← hs]
    exact (List.toFinset_toList (by decide)).symm
  · change ([0, 1] : List (Fin 3)).Perm (Finset.univ.erase 2).toList
    have hs : ([0, 1] : List (Fin 3)).toFinset = Finset.univ.erase 2 := by decide
    rw [← hs]
    exact (List.toFinset_toList (by decide)).symm

/-- All three possible inferred states are checked; no permitted policy
beats cost ten. -/
theorem optimum_ten (j : Fin 3) (l : List (Fin 3))
    (hl : l.Perm (Finset.univ.erase j).toList) :
    10 ≤ weightedCost weights prices j l := by
  have h := lowerCost_le weights prices j l
  have he := lowerCost_perm weights prices j ((fixture_perm j).trans hl.symm)
  rw [← he] at h
  fin_cases j
  · change lowerCost weights prices 0 [1, 2] ≤ _ at h
    rw [exact_tariffs.1] at h
    exact (by norm_num : (10 : ℝ) ≤ 16).trans h
  · change lowerCost weights prices 1 [0, 2] ≤ _ at h
    rw [exact_tariffs.2.1] at h
    exact (by norm_num : (10 : ℝ) ≤ 13).trans h
  · change lowerCost weights prices 2 [0, 1] ≤ _ at h
    rw [exact_tariffs.2.2] at h
    exact h

/-- Actual normalized law (1/4,1/4,1/2) rather than a new probability carrier. -/
def prior : FinDist (Fin 3) :=
  ⟨fun i => weights i / 4, by
    constructor
    · intro i
      fin_cases i <;> norm_num [weights]
    · rw [Fin.sum_univ_three]
      norm_num [weights]⟩

/-- Expected cost is 5/2 for the attaining policy and 13/4 for the
incorrect globally sorted policy under the actual prior. -/
theorem normalized_comparison :
    weightedCost prior.pmf prices 2 [0, 1] = 5 / 2 ∧
    weightedCost prior.pmf prices 1 [0, 2] = 13 / 4 := by
  norm_num [prior, weights, prices, weightedCost, FinDist.pmf]

/-- The alternative all-query tariff exactly recovers the attained value. -/
theorem savings_control :
    allLower weights prices [2, 0, 1] - inferenceSavings weights prices 2 [0, 1] = 10 := by
  rw [← inferred_eq_allLower_sub_savings]
  exact exact_tariffs.2.2

end MathEconLibTest.EqualityQueries
