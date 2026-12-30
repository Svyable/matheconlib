/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure.ForestRadius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Exact three-district path certificate and isolated-district falsifier -/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius.Examples

open Finset

/-- Two lines serving districts A-B and B-C. -/
def pathUsers : Bool → Finset (Fin 3)
  | false => {0, 1}
  | true => {1, 2}

/-- The line costs are 12 and 18. -/
def pathCost : Bool → ℝ
  | false => 12
  | true => 18

/-- The common component label for the connected three-district path. -/
def pathTag : Fin 3 → Unit := fun _ => ()
/-- The smaller deletion side of each edge. -/
def pathSide : Bool → Finset (Fin 3)
  | false => {0}
  | true => {2}

private theorem path_nonnegative (e : Bool) : 0 ≤ pathCost e := by
  cases e <;> norm_num [pathCost]

private theorem path_pairwise (e : Bool) (_ : 0 < pathCost e) :
    (pathUsers e).card ≤ 2 := by
  cases e <;> decide

/-- The middle district is a centroid, with the two singleton smaller sides. -/
def pathCertificate : CentroidCertificate pathUsers pathCost pathTag where
  root := fun _ => 1
  parent := fun _ => 1
  edge := fun i => decide (i = 2)
  depth := fun i => if i = 1 then 0 else 1
  side := pathSide
  parent_edge := by
    intro v hv
    fin_cases v <;> norm_num [pathTag, pathUsers, pathCost] at *
  contains_child := by
    intro v hv
    fin_cases v <;> norm_num [pathTag, pathSide] at *
  downward := by
    intro e v _ h
    cases e <;> norm_num [pathSide] at h
  cut_single := by
    intro e _
    ext f
    simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton]
    cases e <;> cases f <;> norm_num [pathUsers, pathCost, pathSide]
  small_side := by
    intro e _
    refine ⟨(), fun _ _ => rfl, ?_⟩
    have hf : fiber pathTag (univ \ pathSide e) () = univ \ pathSide e := by
      simp [fiber, pathTag]
    rw [hf, card_sdiff_of_subset (subset_univ _), card_univ]
    cases e <;> norm_num [pathSide]
  side_nonempty := by
    intro e _
    cases e <;> simp [pathSide]

/-- All three districts are in the same genuine positive-cost user component. -/
theorem path_connected (i : Fin 3) :
    component pathUsers pathCost i = component pathUsers pathCost 1 := by
  apply (component_eq_iff pathUsers pathCost i 1).2
  fin_cases i
  · exact Relation.EqvGen.rel _ _ ⟨false, by norm_num [pathCost], by decide, by decide⟩
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨true, by norm_num [pathCost], by decide, by decide⟩

private theorem path_balanced (δ : Fin 3 → ℝ) :
    Balanced (component pathUsers pathCost) δ ↔ Balanced pathTag δ := by
  have hu : Balanced pathTag δ ↔ ∑ i, δ i = 0 := by
    constructor
    · exact sum_zero pathTag δ
    · intro h k
      cases k
      simpa [fiber, pathTag] using h
  rw [hu]
  constructor
  · exact sum_zero _ _
  · intro h k
    by_cases hk : k = component pathUsers pathCost 1
    · have hf : fiber (component pathUsers pathCost) univ k = univ := by
        ext i
        simp [fiber, hk, path_connected]
      rw [hf]
      exact h
    · have hf : fiber (component pathUsers pathCost) univ k = ∅ := by
        ext i
        simp [fiber, path_connected, Ne.symm hk]
      rw [hf, sum_empty]

/-- Sharp radius six for the actual positive-cost component, not just an
assumed partition. -/
theorem path_radius {ε : ℝ} (hε : 0 ≤ ε) :
    Safe pathUsers pathCost (component pathUsers pathCost) ε ↔ ε ≤ 6 := by
  have hlabel : Safe pathUsers pathCost (component pathUsers pathCost) ε ↔
      Safe pathUsers pathCost pathTag ε := by
    unfold Safe
    simp_rw [path_balanced]
  rw [hlabel, CentroidCertificate.safe_iff_edges pathUsers pathCost path_nonnegative
    path_pairwise pathCertificate hε]
  constructor
  · intro H
    have h := H false (by
      simp only [pairEdges, mem_filter, mem_univ, true_and]
      norm_num [pathCost, pathUsers])
    norm_num [pathCertificate, pathSide, pathCost] at h
    exact h
  · intro H e _
    cases e <;> norm_num [pathCertificate, pathSide, pathCost] <;> linarith

/-- The equal shares give exactly the bills 6, 15 and 9. -/
theorem path_bills :
    charge pathUsers pathCost univ 0 = 6 ∧
      charge pathUsers pathCost univ 1 = 15 ∧ charge pathUsers pathCost univ 2 = 9 := by
  norm_num [charge, pathUsers, pathCost, Fintype.sum_bool]

/-- Add a separate private-cost district D. -/
def isolatedUsers : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | _ => {3}

/-- Costs 12,18 and 7. -/
def isolatedCost (e : Fin 3) : ℝ :=
  if e = 0 then 12 else if e = 1 then 18 else 7

/-- Every positive globally balanced transfer from A to isolated D violates
the standalone constraint of D, although it preserves total revenue and
respects the per-district change bound. -/
theorem isolated_global_balance_fails {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : Fin 4 → ℝ, (∑ i, δ i) = 0 ∧ (∀ i, |δ i| ≤ ε) ∧
      ¬ Stable isolatedUsers isolatedCost
        (fun i => charge isolatedUsers isolatedCost univ i + δ i) := by
  let δ : Fin 4 → ℝ := fun i => if i = 0 then -ε else if i = 3 then ε else 0
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    simp [δ]
  · intro i
    fin_cases i <;> simp [δ, abs_of_pos hε, hε.le]
  · intro H
    have h := H.2 ({3} : Finset (Fin 4))
    norm_num [δ, charge, cost, isolatedUsers, isolatedCost, Fin.sum_univ_three] at h
    linarith

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius.Examples
