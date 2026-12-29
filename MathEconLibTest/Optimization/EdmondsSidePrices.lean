/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.EdmondsSidePrices
import Mathlib.Tactic

/-! Exact two-user rank-one resource example. -/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset MathEconLib.Optimization.Edmonds
open scoped BigOperators

namespace MathEconLibTest.Optimization

/-- One shared unit of capacity: any nonempty coalition can use at most one. -/
def shared (S : Finset (Fin 2)) : ℝ := if S.Nonempty then 1 else 0

private theorem shared_zero : shared ∅ = 0 := by simp [shared]

private theorem shared_mono : Monotone shared := by
  intro S T h
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := hS.mono h
    simp [shared,hS,hT]
  · unfold shared
    rw [ite_eq_right hS]
    split <;> norm_num

private theorem shared_submod (S T : Finset (Fin 2)) :
    shared (S ∪ T) + shared (S ∩ T) ≤ shared S + shared T := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    simp [shared_zero]
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst T
    simp [shared_zero]
  have hu : (S ∪ T).Nonempty := hS.mono subset_union_left
  by_cases hi : (S ∩ T).Nonempty <;> simp [shared,hS,hT,hu,hi]

/-- High-value user zero must also obey an independent half-unit cap. -/
def rewards (i : Fin 2) : ℝ := if i = 0 then 3 else 1

def capMatrix : Matrix Unit (Fin 2) ℝ := fun _ i => if i = 0 then 1 else 0

def cap : Unit → ℝ := fun _ => 1/2

def halfAllocation : Fin 2 → ℝ := fun _ => 1/2

def sidePrice : Unit → ℝ := fun _ => 2

/-- Test the actual candidate against every coalition, without reducing
the base to its singleton constraints by assumption. -/
theorem half_feasible : sideFeasible shared capMatrix cap halfAllocation := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro S
    by_cases h : S.Nonempty
    · have hc : S.card ≤ 2 := by simpa using S.card_le_univ
      have hc' : (S.card : ℝ) ≤ 2 := by exact_mod_cast hc
      simp only [halfAllocation, sum_const, nsmul_eq_mul, shared, ite_eq_left h]
      linarith
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
      simp [he,shared_zero]
  · norm_num [halfAllocation, shared, Fin.sum_univ_two]
  · intro i
    norm_num [halfAllocation]
  · intro r
    cases r
    norm_num [capMatrix, cap, halfAllocation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ordinary_sorted : Antitone (rewards ∘ Equiv.refl (Fin 2)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [rewards] at *

/-- Ordinary greedy is infeasible after the independent cap is imposed. -/
theorem original_greedy_violates_cap :
    ¬ sideFeasible shared capMatrix cap (greedy shared (Equiv.refl (Fin 2))) := by
  intro h
  have hr := h.2.2 ()
  have h0 : greedy shared (Equiv.refl (Fin 2)) 0 = 1 := by
    unfold greedy
    have he : initial (Equiv.refl (Fin 2)) 1 = {0} := by
      ext i
      fin_cases i <;> simp [initial]
    change shared (initial (Equiv.refl (Fin 2)) 1) -
      shared (initial (Equiv.refl (Fin 2)) 0) = 1
    rw [he, prefix_zero]
    norm_num [shared]
  change (∑ i, capMatrix () i * greedy shared (Equiv.refl (Fin 2)) i) ≤ cap () at hr
  norm_num [Fin.sum_univ_two, capMatrix, cap, h0] at hr

/-- Buying the scarce side resource at price two leaves both adjusted
unit returns equal to one. The native greedy support is therefore one. -/
theorem exact_side_price :
    value rewards halfAllocation = 2 ∧
    sideBill shared rewards capMatrix cap sidePrice = 2 := by
  have ha (i : Fin 2) : adjusted rewards capMatrix sidePrice i = 1 := by
    fin_cases i <;> norm_num [adjusted,rewards,capMatrix,sidePrice,Matrix.mulVec,dotProduct]
  let c := adjusted rewards capMatrix sidePrice
  have hg := greedy_mem shared (order c) shared_zero shared_submod
  have hsupport := (optimal shared (order c) c shared_zero shared_submod (sorted c)).2
  have hv : value c (greedy shared (order c)) = 1 := by
    unfold value
    have hs : ∑ i, greedy shared (order c) i = shared univ := hg.2
    simp only [c, ha, one_mul]
    rw [hs]
    simp [shared]
  constructor
  · norm_num [value,rewards,halfAllocation,Fin.sum_univ_two]
  · unfold sideBill
    change support shared (order c) c + dotProduct cap sidePrice = 2
    rw [← hsupport, hv]
    norm_num [dotProduct, cap, sidePrice]

/-- Direct actual consumer of the native side-price upper bound:
the feasible half-allocation is optimal and price two attains its bill. -/
theorem capped_optimum :
    ∀ x, sideFeasible shared capMatrix cap x → value rewards x ≤ value rewards halfAllocation := by
  intro x hx
  have h := value_le_sideBill shared rewards capMatrix cap sidePrice x
    shared_zero shared_submod hx (fun r => by cases r; norm_num [sidePrice])
  rw [exact_side_price.2] at h
  rwa [exact_side_price.1]

end MathEconLibTest.Optimization
