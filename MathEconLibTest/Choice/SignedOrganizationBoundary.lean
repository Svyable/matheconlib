/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.SignedOrganizationBoundary
public import MathEconLibTest.Choice.OrganizationBoundary
import Mathlib.Tactic

/-! # Signed organization-boundary controls -/

@[expose] public section

open MathEconLib.Choice.OrganizationBoundary
open Finset Relation
open scoped BigOperators

namespace MathEconLibTest.Choice.OrganizationBoundary

private noncomputable def w := signedWeight g t

private theorem w_neg (e : Fin 3 × Fin 3) (h : w e < 0) : e = (0,2) ∨ e = (2,0) := by
  rcases e with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [w, signedWeight, correctedExternal, averaged, g, t] at h
  all_goals norm_num

private theorem floor_zero : signedFloor g t = 0 := by
  classical
  norm_num [signedFloor, pairwiseFloor, correctedExternal, averaged, g, t,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two]

private theorem neg_total_three : negativeTotal w = 3 := by
  classical
  norm_num [negativeTotal, w, signedWeight, correctedExternal, averaged, g, t,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two]

open Classical in
private theorem positive_formula (p : Setoid (Fin 3)) :
    (∑ e, positiveCharge w p e) =
      (if p.r 0 1 then 0 else 1) + (if p.r 1 2 then 0 else 2) := by
  classical
  have h01 : p.r 1 0 ↔ p.r 0 1 := ⟨p.iseqv.symm, p.iseqv.symm⟩
  have h12 : p.r 2 1 ↔ p.r 1 2 := ⟨p.iseqv.symm, p.iseqv.symm⟩
  norm_num [positiveCharge, w, signedWeight, correctedExternal, averaged, g, t,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two, h01, h12]
  split_ifs <;> norm_num

private theorem cut_formula (S : Finset (Fin 3)) (h0 : 0 ∈ S) (h2 : 2 ∉ S) :
    cutCost w S = if 1 ∈ S then 2 else 1 := by
  classical
  unfold cutCost
  rw [positive_formula]
  have h01 : (cutPartition S).r 0 1 ↔ 1 ∈ S := by
    change ((0 : Fin 3) ∈ S) = ((1 : Fin 3) ∈ S) ↔ _
    simp [h0]
  have h12 : (cutPartition S).r 1 2 ↔ 1 ∉ S := by
    change ((1 : Fin 3) ∈ S) = ((2 : Fin 3) ∈ S) ↔ _
    simp [h2]
  by_cases h1 : 1 ∈ S <;> norm_num [h01, h12, h1]

/-- The exact minimum cost one follows from the separating cut, rather than
enumerating all task partitions. -/
theorem three_task_cut_optimal : IsLeast (Set.range (cost g t)) 1 := by
  classical
  let S : Finset (Fin 3) := {0}
  have h0 : 0 ∈ S := by simp [S]
  have h2 : 2 ∉ S := by simp [S]
  have hcost : cutCost w S = 1 := by
    rw [cut_formula S h0 h2]
    simp [S]
  have hmin (U : Finset (Fin 3)) (hu : 0 ∈ U) (hv : 2 ∉ U) :
      cutCost w S ≤ cutCost w U := by
    rw [hcost, cut_formula U hu hv]
    split_ifs <;> norm_num
  obtain ⟨⟨p, hp⟩, hl⟩ := single_pair_optimal_penalty w S h0 h2 w_neg hmin
  rw [neg_total_three, hcost] at hp hl
  have hnum : min (3 : ℝ) 1 = 1 := by norm_num
  rw [hnum] at hp hl
  refine ⟨⟨p, ?_⟩, ?_⟩
  · have he := cost_sub_signedFloor_eq g t p
    change cost g t p - signedFloor g t = penalty w p at he
    rw [floor_zero, sub_zero, hp] at he
    exact he
  · rintro _ ⟨q, rfl⟩
    have hq := hl (Set.mem_range_self q)
    have he := cost_sub_signedFloor_eq g t q
    change cost g t q - signedFloor g t = penalty w q at he
    rw [floor_zero, sub_zero] at he
    rwa [he]

/-- The negative endpoint preference closes a positive chain, obstructing
attainment of the independent-pair floor. -/
theorem three_task_floor_not_attained : ¬ ∃ p : Setoid (Fin 3), cost g t p = signedFloor g t := by
  rw [exists_cost_eq_signedFloor_iff]
  intro h
  have h01 : 0 < signedWeight g t (0,1) := by
    norm_num [signedWeight, correctedExternal, averaged, g, t]
  have h12 : 0 < signedWeight g t (1,2) := by
    norm_num [signedWeight, correctedExternal, averaged, g, t]
  have h02 : signedWeight g t (0,2) < 0 := by
    norm_num [signedWeight, correctedExternal, averaged, g, t]
  exact h 0 2 h02 (EqvGen.trans 0 1 2 (EqvGen.rel 0 1 h01) (EqvGen.rel 1 2 h12))

end MathEconLibTest.Choice.OrganizationBoundary
