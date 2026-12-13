/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Matching.Contracts.LaminarBlockers

/-!
# Controls for least-cost blocker inference

One incumbent and three outsiders with costs 2, 3, 2. The two-edge path breaks
optimality. Completing the triangle removes the cheaper challenger.
-/

@[expose] public section

open MathEconLib.Matching.ObservedContractRejections

namespace MathEconLibTest.LaminarBlockers

/-- A costly middle vertex. -/
def price (a : ℕ) : ℕ := if a = 2 then 3 else 2
private def path : Finset (Finset ℕ) := {{1, 2}, {2, 3}}
private def triangle : Finset (Finset ℕ) := insert {1, 3} path
private def tested : List ℕ := [2, 1, 3]

private theorem sorted : byCost price tested = [2, 1, 3] := by
  apply List.mergeSort_of_pairwise
  decide

private theorem before : ∀ x ∈ ({0} : Finset ℕ), ∀ a ∈ tested.toFinset, x < a := by decide

example : ¬ NestedAt path 2 := by
  intro h
  exact absurd (h {1, 2} (by decide) (by decide) {2, 3} (by decide) (by decide)) (by decide)

example :
    FeasibleBlockers path {0} tested.toFinset (greedyBlockers path {0} price tested) ∧
    FeasibleBlockers path {0} tested.toFinset {2} ∧
    (∑ a ∈ greedyBlockers path {0} price tested, price a) = 4 ∧
    (∑ a ∈ ({2} : Finset ℕ), price a) = 3 := by
  refine ⟨greedyBlockers_feasible _ _ _ _ before, (feasibleBlockers_iff before).mpr ?_, ?_⟩
  · decide
  · rw [greedyBlockers, sorted]
    decide

example {Z : Finset ℕ} (h : FeasibleBlockers triangle {0} tested.toFinset Z) :
    (∑ a ∈ greedyBlockers triangle {0} price tested, price a) ≤ ∑ a ∈ Z, price a := by
  obtain ⟨hz, ht⟩ := (feasibleBlockers_iff before).mp h
  have hcheck : ∀ T ∈ tested.toFinset.powerset,
      Fits triangle 1 ({0} ∪ (tested.toFinset \ T)) →
      (∑ a ∈ greedyBlockers triangle {0} price tested, price a) ≤ ∑ a ∈ T, price a := by
    rw [greedyBlockers, sorted]
    decide
  exact hcheck Z (Finset.mem_powerset.mpr hz) ht

-- Nested menus, ties and repeated tests. The smaller menu has only one free seat.
private def nested : Finset (Finset ℕ) := {{0, 2, 3}, {0, 2, 3, 4, 5}, {6, 7}}
private def tests : List ℕ := [2, 3, 4, 5, 3, 6, 7]

example : greedyBlockers nested {0, 1} price tests = {3, 4, 5} := by
  have hs : byCost price tests = [2, 3, 4, 5, 3, 6, 7] := by
    apply List.mergeSort_of_pairwise
    decide
  rw [greedyBlockers, hs]
  decide

example {Z : Finset ℕ} (h : FeasibleBlockers nested {0, 1} tests.toFinset Z) :
    (∑ a ∈ greedyBlockers nested {0, 1} price tests, price a) ≤ ∑ a ∈ Z, price a := by
  apply greedyBlockers_min_cost price tests (by decide) _ (fun _ _ ↦ Nat.zero_le _) h
  intro a ha
  have check : ∀ b ∈ tests.toFinset, ∀ Y ∈ nested, b ∈ Y →
      ∀ U ∈ nested, b ∈ U → Y ⊆ U ∨ U ⊆ Y := by decide
  exact check a (List.mem_toFinset.mpr ha)

end MathEconLibTest.LaminarBlockers
