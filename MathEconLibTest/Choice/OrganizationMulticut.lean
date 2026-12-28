/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic

/-! Hard multicut regression: two individual minimum cuts cost one each,
but no partition meeting both conflicts costs less than two. -/

set_option linter.privateModule false

open MathEconLib.Choice.OrganizationBoundary Finset Classical
open scoped BigOperators

namespace MathEconLibTest.Choice.OrganizationMulticut

noncomputable section

private def pathWeight (e : Fin 4 × Fin 4) : ℝ :=
  if e = (0,1) ∨ e = (1,0) ∨ e = (2,3) ∨ e = (3,2) then 1 / 2
  else if e = (1,2) ∨ e = (2,1) then 3 / 2 else 0

private def conflicts : Finset (Fin 4 × Fin 4) := {(0,2), (1,3)}

private theorem positive_formula (p : Setoid (Fin 4)) :
    (∑ e, positiveCharge pathWeight p e) =
      (if p.r 0 1 then 0 else 1) +
      (if p.r 1 2 then 0 else 3) +
      (if p.r 2 3 then 0 else 1) := by
  classical
  have h01 : p.r 1 0 ↔ p.r 0 1 := ⟨p.iseqv.symm, p.iseqv.symm⟩
  have h12 : p.r 2 1 ↔ p.r 1 2 := ⟨p.iseqv.symm, p.iseqv.symm⟩
  have h23 : p.r 3 2 ↔ p.r 2 3 := ⟨p.iseqv.symm, p.iseqv.symm⟩
  norm_num [positiveCharge, pathWeight, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_two, h01, h12, h23]
  split_ifs <;> norm_num

private theorem cut_first_cost : cutCost pathWeight ({0} : Finset (Fin 4)) = 1 := by
  rw [cutCost, positive_formula]
  have h01 : ¬ (cutPartition ({0} : Finset (Fin 4))).r 0 1 := by
    change ¬ ((0 : Fin 4) ∈ ({0} : Finset (Fin 4))) = ((1 : Fin 4) ∈ ({0} : Finset (Fin 4)))
    simp
  have h12 : (cutPartition ({0} : Finset (Fin 4))).r 1 2 := by
    change ((1 : Fin 4) ∈ ({0} : Finset (Fin 4))) = ((2 : Fin 4) ∈ ({0} : Finset (Fin 4)))
    simp
  have h23 : (cutPartition ({0} : Finset (Fin 4))).r 2 3 := by
    change ((2 : Fin 4) ∈ ({0} : Finset (Fin 4))) = ((3 : Fin 4) ∈ ({0} : Finset (Fin 4)))
    simp
  norm_num [h01, h12, h23]

private theorem cut_last_cost : cutCost pathWeight ({0,1,2} : Finset (Fin 4)) = 1 := by
  rw [cutCost, positive_formula]
  have h01 : (cutPartition ({0,1,2} : Finset (Fin 4))).r 0 1 := by
    change ((0 : Fin 4) ∈ ({0,1,2} : Finset (Fin 4))) =
      ((1 : Fin 4) ∈ ({0,1,2} : Finset (Fin 4)))
    simp
  have h12 : (cutPartition ({0,1,2} : Finset (Fin 4))).r 1 2 := by
    change ((1 : Fin 4) ∈ ({0,1,2} : Finset (Fin 4))) =
      ((2 : Fin 4) ∈ ({0,1,2} : Finset (Fin 4)))
    simp
  have h23 : ¬ (cutPartition ({0,1,2} : Finset (Fin 4))).r 2 3 := by
    change ¬ ((2 : Fin 4) ∈ ({0,1,2} : Finset (Fin 4))) =
      ((3 : Fin 4) ∈ ({0,1,2} : Finset (Fin 4)))
    simp
  norm_num [h01, h12, h23]

private theorem first_cut_min (S : Finset (Fin 4)) (hs : 0 ∈ S) (ht : 2 ∉ S) :
    cutCost pathWeight ({0} : Finset (Fin 4)) ≤ cutCost pathWeight S := by
  classical
  let p := cutPartition S
  have h02 : ¬ p.r 0 2 := fun h => ht (Eq.mp h hs)
  rw [cut_first_cost, cutCost, positive_formula]
  split_ifs with h01 h12 h23 <;> norm_num
  exact h02 (p.iseqv.trans h01 h12)

private theorem last_cut_min (S : Finset (Fin 4)) (hs : 1 ∈ S) (ht : 3 ∉ S) :
    cutCost pathWeight ({0,1,2} : Finset (Fin 4)) ≤ cutCost pathWeight S := by
  classical
  let p := cutPartition S
  have h13 : ¬ p.r 1 3 := fun h => ht (Eq.mp h hs)
  rw [cut_last_cost, cutCost, positive_formula]
  split_ifs with h01 h12 h23 <;> norm_num
  exact h13 (p.iseqv.trans h12 h23)

/-- Both single-pair minimum cuts have exact cost one. -/
example :
    (∀ S : Finset (Fin 4), 0 ∈ S → 2 ∉ S → 1 ≤ cutCost pathWeight S) ∧
    (∀ S : Finset (Fin 4), 1 ∈ S → 3 ∉ S → 1 ≤ cutCost pathWeight S) ∧
    cutCost pathWeight ({0} : Finset (Fin 4)) = 1 ∧
    cutCost pathWeight ({0,1,2} : Finset (Fin 4)) = 1 := by
  exact ⟨fun S hs ht => cut_first_cost ▸ first_cut_min S hs ht,
    fun S hs ht => cut_last_cost ▸ last_cut_min S hs ht, cut_first_cost, cut_last_cost⟩

/-- Any partition meeting both conflicts must pay at least two, even if it
has more than two blocks. -/
private theorem joint_lower (p : Setoid (Fin 4)) (hp : Separates conflicts p) :
    2 ≤ ∑ e, positiveCharge pathWeight p e := by
  classical
  have h02 : ¬ p.r 0 2 := hp (0,2) (by simp [conflicts])
  have h13 : ¬ p.r 1 3 := hp (1,3) (by simp [conflicts])
  rw [positive_formula]
  by_cases h12 : p.r 1 2
  · have h01 : ¬ p.r 0 1 := fun h => h02 (p.iseqv.trans h h12)
    have h23 : ¬ p.r 2 3 := fun h => h13 (p.iseqv.trans h12 h)
    norm_num [h12, h01, h23]
  · simp only [ite_eq_right h12]
    split_ifs <;> norm_num

/-- The joint optimum of two is attained by the three-block partition. -/
example : IsLeast ((fun p => ∑ e, positiveCharge pathWeight p e) ''
    {p : Setoid (Fin 4) | Separates conflicts p}) 2 := by
  classical
  let p : Setoid (Fin 4) := Setoid.ker fun i => if i = 0 then (0 : ℕ)
    else if i = 3 then 2 else 1
  have hp : Separates conflicts p := by
    intro e he
    have he' : e = (0,2) ∨ e = (1,3) := by simpa [conflicts] using he
    rcases he' with rfl | rfl <;> norm_num [p, Setoid.ker]
  refine ⟨⟨p, hp, ?_⟩, ?_⟩
  · change (∑ e, positiveCharge pathWeight p e) = 2
    rw [positive_formula]
    norm_num [p, Setoid.ker]
  · rintro _ ⟨q, hq, rfl⟩
    exact joint_lower q hq

end

end MathEconLibTest.Choice.OrganizationMulticut
