/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.EdmondsMarginalOrders
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Attaining additive example and complementarity falsifier

Unit additive capacities produce pay one for every participant and every
lottery. With two complementary players whose grand coalition has capacity
one and singleton capacity zero, the upper-bound base is empty; even uniform
Shapley cannot satisfy both singleton upper bounds.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.EdmondsMarginalOrders

open Finset MathEconLib.Probability
open MathEconLib.Optimization.Edmonds MathEconLib.Examples.MarginalOrders
open MathEconLib.Examples.EdmondsMarginalOrders

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unit additive capacity. -/
def unitCapacity (S : Finset I) : ℝ := S.card

/-- Every order gives exactly one unit to each participant. -/
theorem unit_pay (r : OrderOf I) (i : I) : pay unitCapacity r i = 1 := by
  unfold pay unitCapacity
  dsimp only
  rw [card_insert_of_notMem (by simp [prior])]
  push_cast
  ring

/-- Every lottery gives the same allocation. -/
theorem unit_expected (d : FinDist (OrderOf I)) (i : I) :
    expectedMarginal unitCapacity d i = 1 := by
  simp only [expectedMarginal, unit_pay, FinDist.expect_const]

/-- The additive example meets the actual native Edmonds base. -/
theorem unit_base (d : FinDist (OrderOf I)) :
    expectedMarginal unitCapacity d ∈ base unitCapacity := by
  apply expectedMarginal_mem_base
  · simp [unitCapacity]
  · intro S T
    unfold unitCapacity
    exact_mod_cast (le_of_eq (card_union_add_card_inter S T))

/-- A two-player complementary capacity, positive only when both are present. -/
def complementarity (S : Finset Bool) : ℝ := if S.card = 2 then 1 else 0

/-- Normalization is retained: the missing premise is submodularity. -/
theorem complementarity_normalized : complementarity ∅ = 0 := by
  norm_num [complementarity]

/-- The two singleton coalitions violate the submodular inequality. -/
theorem complementarity_not_submodular :
    ¬ ∀ S T, complementarity (S ∪ T) + complementarity (S ∩ T) ≤
      complementarity S + complementarity T := by
  intro h
  have hu : ({false} : Finset Bool) ∪ {true} = univ := by
    ext i
    cases i <;> simp
  have hi : ({false} : Finset Bool) ∩ {true} = ∅ := by
    ext i
    cases i <;> simp
  have h' := h {false} {true}
  rw [hu, hi] at h'
  norm_num [complementarity] at h'

/-- No allocation can respect the two zero singleton bounds and distribute
the full grand-coalition capacity of one. -/
theorem complementarity_no_base (x : Bool → ℝ) :
    x ∉ base complementarity := by
  intro h
  have hf := h.1 {false}
  have ht := h.1 {true}
  have hsum := h.2
  norm_num [complementarity, Fintype.sum_bool] at hf ht hsum
  linarith

/-- Every actual permutation marginal fails, not just one unlucky order. -/
theorem complementarity_no_pay (r : OrderOf Bool) :
    pay complementarity r ∉ base complementarity := complementarity_no_base _

/-- Every expected marginal fails, including the uniform Shapley allocation. -/
theorem complementarity_no_lottery (d : FinDist (OrderOf Bool)) :
    expectedMarginal complementarity d ∉ base complementarity := complementarity_no_base _

/-- Uniform random orders are not a remedy for violated submodularity. -/
theorem complementarity_no_shapley :
    letI : Nonempty (OrderOf Bool) := ⟨Fintype.equivFin Bool⟩
    expectedMarginal complementarity (FinDist.uniform (α := OrderOf Bool))
      ∉ base complementarity := by
  let _ : Nonempty (OrderOf Bool) := ⟨Fintype.equivFin Bool⟩
  exact complementarity_no_lottery FinDist.uniform

/-- One reusable unit of shared capacity. -/
def rankOne (S : Finset I) : ℝ := if S.Nonempty then 1 else 0

omit [Fintype I] in
/-- The capacity is submodular: if both sets are nonempty, their union
contributes one and their intersection contributes at most one. -/
theorem rankOne_submodular (S T : Finset I) :
    rankOne (S ∪ T) + rankOne (S ∩ T) ≤ rankOne S + rankOne T := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    simp [rankOne]
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst T
    simp [rankOne]
  have hU : (S ∪ T).Nonempty := hS.mono subset_union_left
  unfold rankOne
  rw [ite_eq_left hU, ite_eq_left hS, ite_eq_left hT]
  split <;> norm_num

/-- Under rank-one capacity exactly the first arrival receives the unit. -/
theorem rankOne_pay (r : OrderOf I) (i : I) :
    pay rankOne r i = if (r i).val = 0 then 1 else 0 := by
  by_cases h : (r i).val = 0
  · have hP : prior (fun j ↦ (r j).val) univ i = ∅ := by
      ext j
      simp [prior, h]
    simp [pay, rankOne, hP, h]
  · have hp : 0 < (r i).val := Nat.pos_of_ne_zero h
    have hP : (prior (fun j ↦ (r j).val) univ i).Nonempty := by
      refine ⟨r.symm ⟨0, Nat.zero_lt_of_lt (r i).isLt⟩, ?_⟩
      rw [prior, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hp
    have hI : (insert i (prior (fun j ↦ (r j).val) univ i)).Nonempty :=
      ⟨i, mem_insert_self _ _⟩
    simp [pay, rankOne, hP, hI, h]

/-- Being an efficient feasible Shapley allocation does not imply maximizing
an arbitrary linear surplus. One positive-probability arrival order loses the
unit when only the second arrival is rewarded. -/
theorem rankOne_shapley_not_every_linear_optimum :
    letI : Nonempty (OrderOf Bool) := ⟨Fintype.equivFin Bool⟩
    ∃ w : Bool → ℝ, expectedMarginal rankOne (FinDist.uniform (α := OrderOf Bool)) ∉
      MathEconLib.Choice.maximizers (MathEconLib.Preferences.Preference.ofUtility (value w))
        (base rankOne) := by
  let r : OrderOf Bool := Fintype.equivFin Bool
  let z : Fin (Fintype.card Bool) := ⟨0, by decide⟩
  let o : Fin (Fintype.card Bool) := ⟨1, by decide⟩
  let b := r.symm o
  let r' : OrderOf Bool := r.trans (Equiv.swap z o)
  let w : Bool → ℝ := fun i ↦ if i = b then 1 else 0
  let _ : Nonempty (OrderOf Bool) := ⟨r⟩
  let d : FinDist (OrderOf Bool) := FinDist.uniform
  refine ⟨w, ?_⟩
  intro h
  have h0 : rankOne (∅ : Finset Bool) = 0 := by simp [rankOne]
  have hr : 0 < d.pmf r := by
    change 0 < (FinDist.uniform (α := OrderOf Bool)).pmf r
    rw [FinDist.uniform_pmf]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩))
  have hopt := (expectedMarginal_optimal_iff rankOne h0 rankOne_submodular d
    (order w) w (sorted w)).mp h r hr
  have hpay0 : pay rankOne r b = 0 := by
    rw [rankOne_pay]
    change (if (r (r.symm o)).val = 0 then 1 else 0) = 0
    rw [Equiv.apply_symm_apply]
    norm_num [o]
  have hpay1 : pay rankOne r' b = 1 := by
    rw [rankOne_pay]
    change (if ((Equiv.swap z o) (r (r.symm o))).val = 0 then 1 else 0) = 1
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_right]
    norm_num [z]
  have hv (x : Bool → ℝ) : value w x = x b := by
    simp [value, w, ite_mul]
  have hbetter := ((MathEconLib.Choice.mem_maximizers_ofUtility _).mp hopt).2
    (pay_mem_base rankOne h0 rankOne_submodular r')
  change value w (pay rankOne r') ≤ value w (pay rankOne r) at hbetter
  rw [hv, hv, hpay1, hpay0] at hbetter
  norm_num at hbetter

end MathEconLibTest.EdmondsMarginalOrders

