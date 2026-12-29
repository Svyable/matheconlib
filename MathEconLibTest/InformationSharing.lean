/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.InformationSharing
import Mathlib.Tactic

/-! Two agents share binary state information. Every coalition weakly
gains from refinement, but the first member's uniform-order payment falls. -/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset MathEconLib.Probability MathEconLib.Decision
open MathEconLib.Examples.MarginalOrders
open scoped BigOperators

namespace MathEconLibTest.InformationSharing

/-- Utility for a correct binary-state prediction. -/
def guess (a θ : Bool) : ℝ := if a = θ then 1 else 0

/-- At least one member provides accurate information in the fine regime. -/
def fine (S : Finset (Fin 2)) (θ : Bool) : FinDist Bool :=
  if S.Nonempty then FinDist.pure θ else FinDist.pure false

/-- In the coarse regime only member zero can retain the accurate report. -/
def coarseChannel (S : Finset (Fin 2)) (y : Bool) : FinDist Bool :=
  if 0 ∈ S then FinDist.pure y else FinDist.pure false

private theorem blind_value :
    decisionValue (FinDist.uniform : FinDist Bool) (fun _ => FinDist.pure false) guess = 1/2 := by
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue
    (FinDist.uniform : FinDist Bool) (fun _ => FinDist.pure false) guess
  rw [← hr, rulePayoff]
  simp only [FinDist.expect_pure]
  rw [FinDist.expect_eq_sum, Fintype.sum_bool]
  simp only [FinDist.uniform_pmf, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
  cases h : r false <;> norm_num [guess,h]

private theorem perfect_value :
    decisionValue (FinDist.uniform : FinDist Bool) (fun θ => FinDist.pure θ) guess = 1 := by
  have hl := rulePayoff_le_decisionValue (FinDist.uniform : FinDist Bool)
    (fun θ => FinDist.pure θ) guess id
  have hOne : rulePayoff (FinDist.uniform : FinDist Bool)
      (fun θ => FinDist.pure θ) guess id = 1 := by
    simp [rulePayoff, FinDist.expect_pure, guess, FinDist.expect_const]
  rw [hOne] at hl
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue
    (FinDist.uniform : FinDist Bool) (fun θ => FinDist.pure θ) guess
  have hu : rulePayoff (FinDist.uniform : FinDist Bool) (fun θ => FinDist.pure θ) guess r ≤ 1 := by
    simp only [rulePayoff, FinDist.expect_pure]
    have h := (FinDist.uniform : FinDist Bool).expect_mono (fun θ => guess (r θ) θ)
      (fun _ => (1 : ℝ)) (fun θ => by unfold guess; split <;> norm_num)
    rwa [FinDist.expect_const] at h
  rw [hr] at hu
  exact le_antisymm hu hl

/-- Exact native decision-value functions, not assigned coalition numbers. -/
theorem fine_value (S : Finset (Fin 2)) :
    decisionValue (FinDist.uniform : FinDist Bool) (fine S) guess =
      if S.Nonempty then 1 else 1/2 := by
  by_cases h : S.Nonempty
  · have he : fine S = (fun θ => FinDist.pure θ) := by
      funext θ
      unfold fine
      exact ite_eq_left h
    rw [he, ite_eq_left h]
    exact perfect_value
  · have he : fine S = (fun _ => FinDist.pure false) := by
      funext θ
      unfold fine
      exact ite_eq_right h
    rw [he, ite_eq_right h]
    exact blind_value

theorem coarse_value (S : Finset (Fin 2)) :
    decisionValue (FinDist.uniform : FinDist Bool) (garbledCoalition fine coarseChannel S) guess =
      if 0 ∈ S then 1 else 1/2 := by
  by_cases h : 0 ∈ S
  · have hS : S.Nonempty := ⟨0,h⟩
    have he : garbledCoalition fine coarseChannel S = (fun θ => FinDist.pure θ) := by
      funext θ
      unfold garbledCoalition fine
      rw [ite_eq_left hS, FinDist.finMixture_pure_left]
      exact ite_eq_left h
    rw [he, ite_eq_left h]
    exact perfect_value
  · have he : garbledCoalition fine coarseChannel S = (fun _ => FinDist.pure false) := by
      funext θ
      unfold garbledCoalition fine
      by_cases hS : S.Nonempty
      · rw [ite_eq_left hS, FinDist.finMixture_pure_left]
        exact ite_eq_right h
      · rw [ite_eq_right hS, FinDist.finMixture_pure_left]
        exact ite_eq_right h
    rw [he, ite_eq_right h]
    exact blind_value

/-- The two explicit orders for two participants. -/
def forward : OrderOf (Fin 2) :=
  finCongr (Fintype.card_fin 2).symm

instance orderNonempty : Nonempty (OrderOf (Fin 2)) := ⟨forward⟩

def reverse : OrderOf (Fin 2) := (Equiv.swap 0 1).trans forward

private theorem forward_val (i : Fin 2) : (forward i).val = i.val := by
  rfl

private theorem reverse_val (i : Fin 2) : (reverse i).val = ((Equiv.swap 0 1) i).val := by
  simp [reverse, forward_val]

private theorem orders_ne : forward ≠ reverse := by
  intro h
  have he := congrArg (fun r : OrderOf (Fin 2) => (r 0).val) h
  simp [forward_val, reverse_val] at he

private theorem card_orders : Fintype.card (OrderOf (Fin 2)) = 2 := by
  rw [Fintype.card_equiv forward, Fintype.card_fin]
  decide

private theorem all_orders : (univ : Finset (OrderOf (Fin 2))) = {forward, reverse} := by
  symm
  apply Finset.eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, card_orders]
  simp [orders_ne]

private theorem forward_prior : prior (fun i => (forward i).val) univ 0 = ∅ := by
  ext i
  simp [prior, forward_val]

private theorem reverse_prior : prior (fun i => (reverse i).val) univ 0 = {1} := by
  ext i
  fin_cases i <;> simp [prior, reverse_val]

private theorem uniform_share_zero (v : Finset (Fin 2) → ℝ) :
    (FinDist.uniform : FinDist (OrderOf (Fin 2))).expect (fun r => pay v r 0) =
      (v {0} - v ∅) / 2 + (v univ - v {1}) / 2 := by
  rw [FinDist.expect_eq_sum, all_orders, sum_insert (by simpa using orders_ne),
    sum_singleton]
  simp only [FinDist.uniform_pmf, card_orders, Nat.cast_ofNat, smul_eq_mul, pay,
    forward_prior, reverse_prior, insert_empty_eq]
  have hh : (insert (0 : Fin 2) {1} : Finset (Fin 2)) = univ := by
    ext i
    fin_cases i <;> simp
  rw [hh]
  ring

/-- Exact native allocation for member zero: initially half a unit,
after refinement a quarter of a unit. -/
theorem share_falls :
    informationShare (FinDist.uniform : FinDist Bool) fine guess
      (FinDist.uniform : FinDist (OrderOf (Fin 2))) 0 = 1/4 ∧
    informationShare (FinDist.uniform : FinDist Bool) (garbledCoalition fine coarseChannel) guess
      (FinDist.uniform : FinDist (OrderOf (Fin 2))) 0 = 1/2 := by
  constructor
  · rw [informationShare, uniform_share_zero]
    simp only [fine_value]
    norm_num [Finset.univ_nonempty]
  · rw [informationShare, uniform_share_zero]
    simp only [coarse_value]
    norm_num

/-- Pointwise information improvement and a strict individual loss coexist.
Grand-coalition and empty-coalition values have not changed. -/
theorem blackwell_not_shapley_monotone :
    (∀ S : Finset (Fin 2), 0 ≤ coalitionGain (FinDist.uniform : FinDist Bool) fine coarseChannel guess S) ∧
    coalitionGain (FinDist.uniform : FinDist Bool) fine coarseChannel guess univ = 0 ∧
    coalitionGain (FinDist.uniform : FinDist Bool) fine coarseChannel guess ∅ = 0 ∧
    informationShare (FinDist.uniform : FinDist Bool) fine guess
        (FinDist.uniform : FinDist (OrderOf (Fin 2))) 0 <
      informationShare (FinDist.uniform : FinDist Bool) (garbledCoalition fine coarseChannel) guess
        (FinDist.uniform : FinDist (OrderOf (Fin 2))) 0 := by
  refine ⟨coalitionGain_nonneg _ _ _ _, ?_, ?_, ?_⟩
  · rw [coalitionGain, fine_value, coarse_value]
    norm_num [Finset.univ_nonempty]
  · rw [coalitionGain, fine_value, coarse_value]
    norm_num
  · rw [share_falls.1, share_falls.2]
    norm_num

end MathEconLibTest.InformationSharing
