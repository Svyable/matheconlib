/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.TwoSenderPersuasion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative overlap in the binary persuasion example

A downstream review client of Yuanhongde Wang's MEL #1888,
22088bd2cc35939adea7e049cd7cb7ee5a6e4eef. It keeps the donor source and
its receiver definition unchanged.

At an optimal receiver, the sum of the two conditional sender deficits
from their unit cap is exactly the overlap of the two state-conditioned
joint laws. This is the classical binary testing overlap identity, here
in the donor's arbitrary tie-rule and sender-payoff semantics. Conditional
independence additionally provides a lower bound from the product of the
two individual overlaps. The result quantifies a failure of separation;
it is not a complexity claim or a new core persuasion abstraction.
-/

@[expose] public noncomputable section

open Finset MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLib.Examples.GameTheory.TwoSenderPersuasion

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Common probability mass of the two state-conditioned joint laws. -/
def jointOverlap (σ : Profile M) : ℝ :=
  ∑ z : Bool → M, min ((messages σ false).pmf z) ((messages σ true).pmf z)

/-- Common probability mass of one sender's two message laws. -/
def senderOverlap (σ : Profile M) (j : Bool) : ℝ :=
  ∑ m : M, min ((σ j false).pmf m) ((σ j true).pmf m)

private theorem receiver_mass (R : Receiver M) (σ : Profile M) (z : Bool → M) (i : Bool) :
    (messages σ i).pmf z * (R.guess σ z).pmf i =
      max ((messages σ false).pmf z) ((messages σ true).pmf z) * (R.guess σ z).pmf i := by
  by_cases hp : 0 < (R.guess σ z).pmf i
  · have hl : max ((messages σ false).pmf z) ((messages σ true).pmf z) ≤
        (messages σ i).pmf z :=
      max_le (R.optimal σ z i hp false) (R.optimal σ z i hp true)
    have hu : (messages σ i).pmf z ≤
        max ((messages σ false).pmf z) ((messages σ true).pmf z) := by
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [le_antisymm hu hl]
  · have hz := le_antisymm (le_of_not_gt hp) ((R.guess σ z).nonneg i)
    rw [hz, mul_zero, mul_zero]

/-- The total payoff over both conditional units is independent of tie
selection and equals the sum of the winning state likelihoods. -/
theorem payoff_sum_eq_max (R : Receiver M) (σ : Profile M) :
    (game R).payoff false σ + (game R).payoff true σ =
      ∑ z : Bool → M, max ((messages σ false).pmf z) ((messages σ true).pmf z) := by
  change (messages σ false).expect (fun z ↦ (R.guess σ z).pmf false) +
    (messages σ true).expect (fun z ↦ (R.guess σ z).pmf true) = _
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [receiver_mass R σ z false, receiver_mass R σ z true, ← mul_add]
  have h := (R.guess σ z).sum_one
  rw [Fintype.sum_bool] at h
  rw [add_comm ((R.guess σ z).pmf false), h, mul_one]

/-- Entire conditional payoff loss is overlap mass; arbitrary optimal tie
randomization can distribute this loss, but cannot alter its sum. -/
theorem deficit_eq_overlap (R : Receiver M) (σ : Profile M) :
    (1 - (game R).payoff false σ) + (1 - (game R).payoff true σ) = jointOverlap σ := by
  have htot :
      (∑ z : Bool → M, max ((messages σ false).pmf z) ((messages σ true).pmf z)) +
        jointOverlap σ = 2 := by
    unfold jointOverlap
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ z : Bool → M, ((messages σ false).pmf z + (messages σ true).pmf z) := by
        apply Finset.sum_congr rfl
        intro z _
        exact max_add_min _ _
      _ = 2 := by
        rw [Finset.sum_add_distrib, (messages σ false).sum_one, (messages σ true).sum_one]
        norm_num
  linarith [payoff_sum_eq_max R σ]

/-- A pair of marginal overlap masses supplies a lower bound on the common
joint mass at the corresponding pair of labels. -/
omit [DecidableEq M] in
theorem overlap_cell_bound (σ : Profile M) (z : Bool → M) :
    (∏ j : Bool, min ((σ j false).pmf (z j)) ((σ j true).pmf (z j))) ≤
      min ((messages σ false).pmf z) ((messages σ true).pmf z) := by
  change _ ≤ min (∏ j : Bool, (σ j false).pmf (z j)) (∏ j : Bool, (σ j true).pmf (z j))
  exact le_min (prod_le_prod₀ (fun j _ ↦ le_min ((σ j false).nonneg _) ((σ j true).nonneg _))
      (fun _ _ ↦ min_le_left _ _))
    (prod_le_prod₀ (fun j _ ↦ le_min ((σ j false).nonneg _) ((σ j true).nonneg _))
      (fun _ _ ↦ min_le_right _ _))

/-- Conditional independence makes the product of individual overlaps a
valid quantitative lower bound, not just a zero/nonzero separation test. -/
omit [DecidableEq M] in
theorem jointOverlap_ge_product (σ : Profile M) :
    (∏ j : Bool, senderOverlap σ j) ≤ jointOverlap σ := by
  unfold senderOverlap jointOverlap
  calc
    _ = ∑ z : Bool → M, ∏ j : Bool,
        min ((σ j false).pmf (z j)) ((σ j true).pmf (z j)) := by
      rw [← Fintype.piFinset_univ]
      exact Finset.prod_univ_sum (fun _ ↦ Finset.univ)
        (fun j m ↦ min ((σ j false).pmf m) ((σ j true).pmf m))
    _ ≤ _ := Finset.sum_le_sum fun z _ ↦ overlap_cell_bound σ z

/-- Whatever optimal tie rule is used, one sender loses at least half the
product of the individual overlap masses relative to the unit cap. The
donor shows that this cap is attainable by revelation when labels suffice. -/
theorem exists_deficit_ge_half_product (R : Receiver M) (σ : Profile M) :
    ∃ i, (∏ j : Bool, senderOverlap σ j) / 2 ≤ 1 - (game R).payoff i σ := by
  have h := jointOverlap_ge_product σ
  rw [← deficit_eq_overlap R σ] at h
  by_contra! hh
  linarith [hh false, hh true]

/-- Complete pooling and a fair receiver attain the half-product bound in
both players' conditional units. -/
theorem pooling_sharp :
    let σ : Profile Bool := fun _ _ ↦ FinDist.pure false
    (∏ j : Bool, senderOverlap σ j) = 1 ∧
      ∀ i, 1 - (game (fairReceiver Bool)).payoff i σ = 1 / 2 := by
  let σ : Profile Bool := fun _ _ ↦ FinDist.pure false
  change (∏ j : Bool, senderOverlap σ j) = 1 ∧ _
  have hs (j : Bool) : senderOverlap σ j = 1 := by
    unfold senderOverlap
    simp only [σ, min_self]
    exact (FinDist.pure false).sum_one
  refine ⟨Finset.prod_eq_one fun j _ ↦ hs j, ?_⟩
  intro i
  change 1 - (messages σ i).expect (fun z ↦ ((fairReceiver Bool).guess σ z).pmf i) = 1 / 2
  have h (z : Bool → Bool) :
      ((fairReceiver Bool).guess σ z).pmf i = 1 / 2 := by
    have he : (messages σ false).pmf z = (messages σ true).pmf z := rfl
    have hg : (fairReceiver Bool).guess σ z = FinDist.uniform := by
      change (if (messages σ false).pmf z < (messages σ true).pmf z then FinDist.pure true
        else if (messages σ true).pmf z < (messages σ false).pmf z then FinDist.pure false
        else FinDist.uniform) = _
      rw [he]
      simp
    rw [hg, FinDist.uniform_pmf]
    norm_num
  have he : (fun z ↦ ((fairReceiver Bool).guess σ z).pmf i) = fun _ ↦ (1 / 2 : ℝ) :=
    funext h
  rw [he, FinDist.expect_const]
  norm_num

end MathEconLib.Examples.GameTheory.TwoSenderPersuasion

end
