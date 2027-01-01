/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Map
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite sampling under a uniform random permutation

A fixed slot has uniform unit marginal; a fixed unit enters a slot set with probability
equal to its population fraction. These supply the shared sample mean for complete
randomization and the Neyman moment formulas, without choosing an assignment estimand.
The slot-inclusion proof adapts Tetsuya's Lean sketch in review
https://github.com/matheconlib/matheconlib/pull/1476#pullrequestreview-6579626656.
The scalar slot and moment proofs are from Sven's reviewed #1476 and #1537.
See Imbens and Rubin (2015), Chapters 5–6, DOI 10.1017/CBO9781139025751.

Two samples drawn using one permutation may overlap. The covariance of their totals
is the population covariance times the excess intersection size over independent draws.
The samples need not cover the population or have the same size.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist.Permutation

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean of responses over fixed slots filled by a permutation. -/
def sampleMean (s : Finset I) (y : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  (∑ i ∈ s, y (π i)) / s.card

section Marginal

variable [Nonempty I]

private theorem slot_scalar (y : I → ℝ) (i : I) :
    FinDist.uniform.expect (fun π : Equiv.Perm I ↦ y (π i)) =
      (∑ j, y j) / Fintype.card I := by
  let a (j : I) := FinDist.uniform.expect (fun π : Equiv.Perm I ↦ y (π j))
  have he (j : I) : a j = a i := by
    simp only [a, FinDist.expect_uniform, Fintype.expect_eq_sum_div_card]
    simpa [Equiv.Perm.mul_apply] using congrArg (fun r : ℝ ↦ r / Fintype.card (Equiv.Perm I))
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun π : Equiv.Perm I ↦ y (π i))
  have ht : ∑ j, a j = ∑ j, y j := by
    simp only [a, FinDist.expect, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, Equiv.sum_comp]
    exact FinDist.uniform.expect_const (α := Equiv.Perm I) (∑ j, y j)
  simp_rw [he] at ht
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
    ((mul_comm _ _).trans ht)

/-- Each fixed slot under a uniform permutation has the uniform unit law. -/
theorem slot_marginal (i : I) :
    (uniform (α := Equiv.Perm I)).map (fun π ↦ π i) = (uniform (α := I)) := by
  apply FinDist.ext
  intro j
  calc
    ((uniform (α := Equiv.Perm I)).map (fun π ↦ π i)).pmf j =
        (uniform (α := Equiv.Perm I)).expect (fun π ↦ if π i = j then (1 : ℝ) else 0) := by
      rw [FinDist.pmf_eq_coe, FinDist.map_apply]
      simp only [FinDist.expect, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_filter, FinDist.pmf_eq_coe]
    _ = (Fintype.card I : ℝ)⁻¹ := by
      rw [slot_scalar (fun k : I ↦ if k = j then (1 : ℝ) else 0) i]
      simp [one_div]
    _ = (uniform (α := I)).pmf j := (uniform_pmf j).symm

/-- The slot law transports every real-module-valued expectation, not only scalar responses. -/
theorem expect_slot {V : Type*} [AddCommMonoid V] [Module ℝ V] (y : I → V) (i : I) :
    (uniform (α := Equiv.Perm I)).expect (fun π ↦ y (π i)) =
      (uniform (α := I)).expect y := by
  calc
    _ = ((uniform (α := Equiv.Perm I)).map (fun π ↦ π i)).expect y :=
      (FinDist.expect_map _ _ y).symm
    _ = _ := by rw [slot_marginal]

/-- Under a uniform permutation, each unit fills one of the slots in `s` with probability
`|s| / N`. Direct proof by symmetry. -/
theorem prob_slot (s : Finset I) (i : I) :
    (FinDist.uniform (α := Equiv.Perm I)).probEvent {π | decide (π.symm i ∈ s) = true} =
      s.card / Fintype.card I := by
  let q (j : I) : ℝ := ∑ π : Equiv.Perm I, if π.symm j ∈ s then 1 else 0
  have hq (j : I) : q j = q i := by
    simpa [q, Equiv.Perm.mul_def] using (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
      fun π : Equiv.Perm I ↦ if π.symm j ∈ s then (1 : ℝ) else 0).symm
  have ht : ∑ j, q j = Fintype.card (Equiv.Perm I) * s.card := by
    simp only [q]
    rw [sum_comm]
    have (π : Equiv.Perm I) : ∑ j, (if π.symm j ∈ s then (1 : ℝ) else 0) = s.card := by
      rw [Equiv.sum_comp π.symm (fun j ↦ if j ∈ s then (1 : ℝ) else 0)]; simp
    simp [this]
  simp_rw [hq] at ht
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hP : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : (FinDist.uniform (α := Equiv.Perm I)).probEvent {π | decide (π.symm i ∈ s) = true} =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * q i := by
    rw [FinDist.probEvent_eq_sum_ite, mul_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    by_cases h : π.symm i ∈ s
    · simp [h]
    · simp [h]
  rw [this]
  field_simp
  linarith

/-- The mean of a nonempty sample is unbiased for the population mean. -/
theorem sampleMean_unbiased (s : Finset I) (hs : s.Nonempty) (y : I → ℝ) :
    FinDist.uniform.expect (sampleMean s y) = (∑ i, y i) / Fintype.card I := by
  have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp only [FinDist.expect, smul_eq_mul, sampleMean, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  have he (i : I) : (∑ π : Equiv.Perm I, FinDist.uniform.pmf π * y (π i)) =
      (∑ j, y j) / Fintype.card I := by
    change (uniform (α := Equiv.Perm I)).expect (fun π ↦ y (π i)) = _
    rw [expect_slot, expect_uniform, Fintype.expect_eq_sum_div_card]
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

end Marginal

/-- Deviation from the finite population mean. -/
def centered (x : I → ℝ) (i : I) : ℝ := x i - (∑ j, x j) / Fintype.card I

/-- Finite population covariance with denominator N − 1. -/
def popCov (x y : I → ℝ) : ℝ :=
  (∑ i, centered x i * centered y i) / (Fintype.card I - 1 : ℝ)

/-- Centered sample total over a set of positions in a permutation. -/
def centeredTotal (s : Finset I) (x : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  ∑ i ∈ s, centered x (π i)

omit [DecidableEq I] in
/-- The population-centered responses sum to zero, including the empty population. -/
theorem sum_centered (x : I → ℝ) : ∑ i, centered x i = 0 := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [centered, sum_sub_distrib, mul_div_cancel₀ _ hn]

private def pair (x y : I → ℝ) (i j : I) : ℝ :=
  uniform.expect (fun π : Equiv.Perm I ↦ centered x (π i) * centered y (π j))

private theorem diagonal (x y : I → ℝ) (i : I) :
    pair x y i i * Fintype.card I = ∑ j, centered x j * centered y j := by
  have he (j : I) : pair x y j j = pair x y i i := by
    simp only [pair, expect_uniform, Fintype.expect_eq_sum_div_card]
    congr 1
    simpa [Equiv.Perm.mul_apply] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
        fun π : Equiv.Perm I ↦ centered x (π i) * centered y (π i))
  have ht : ∑ j, pair x y j j = ∑ j, centered x j * centered y j := by
    simp only [pair, expect, smul_eq_mul]
    rw [sum_comm]
    have hp (π : Equiv.Perm I) :
        ∑ j, centered x (π j) * centered y (π j) = ∑ j, centered x j * centered y j :=
      Equiv.sum_comp π (fun j ↦ centered x j * centered y j)
    simp only [← mul_sum, hp]
    exact uniform.expect_const (α := Equiv.Perm I) _
  simp_rw [he] at ht
  simpa [mul_comm] using ht

private theorem offDiagonal (x y : I → ℝ) {i j : I} (hij : i ≠ j) :
    pair x y i j * (Fintype.card I - 1 : ℝ) = -pair x y i i := by
  have he (k : I) (hk : k ≠ i) : pair x y i k = pair x y i j := by
    simp only [pair, expect_uniform, Fintype.expect_eq_sum_div_card]
    congr 1
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hk.symm] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k))
        fun π : Equiv.Perm I ↦ centered x (π i) * centered y (π j))
  have ht : ∑ k, pair x y i k = 0 := by
    simp only [pair, expect, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, Equiv.sum_comp, sum_centered, mul_zero, sum_const_zero]
  have hu : ∑ k ∈ univ.erase i, pair x y i k =
      ∑ _k ∈ univ.erase i, pair x y i j :=
    sum_congr rfl fun k hk ↦ he k (mem_erase.mp hk).1
  rw [← sum_erase_add _ _ (mem_univ i), hu, sum_const, card_erase_of_mem (mem_univ i),
    card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one] at ht
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_left ht

private theorem pair_formula (x y : I → ℝ) (hn : 1 < Fintype.card I) (i j : I) :
    pair x y i j = ((if i = j then 1 else 0) - 1 / (Fintype.card I : ℝ)) * popCov x y := by
  have hn' : (1 : ℝ) < Fintype.card I := by exact_mod_cast hn
  have h₀ : (Fintype.card I : ℝ) ≠ 0 := by linarith
  have h₁ : (Fintype.card I : ℝ) - 1 ≠ 0 := by linarith
  unfold popCov
  rw [← diagonal x y i]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    field_simp
  simp only [hij, ↓reduceIte]
  have h := offDiagonal x y hij
  field_simp
  linarith

/-- Exact covariance of two without-replacement totals, allowing arbitrary overlap. -/
theorem covariance_totals (s t : Finset I) (x y : I → ℝ) (hn : 1 < Fintype.card I) :
    uniform.expect (fun π ↦ centeredTotal s x π * centeredTotal t y π) =
      ((s ∩ t).card - (s.card : ℝ) * t.card / Fintype.card I) * popCov x y := by
  have hexp : uniform.expect (fun π ↦ centeredTotal s x π * centeredTotal t y π) =
      ∑ i ∈ s, ∑ j ∈ t, pair x y i j := by
    simp only [centeredTotal, pair, expect, smul_eq_mul, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_comm
  rw [hexp]
  simp_rw [pair_formula x y hn]
  simp only [← sum_mul, sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
  rw [sum_boole, show s.filter (· ∈ t) = s ∩ t by ext; simp]
  ring

/-- Error of the sample mean relative to the population mean. -/
def meanError (s : Finset I) (x : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  sampleMean s x π - (∑ i, x i) / Fintype.card I

omit [DecidableEq I] in
/-- On nonempty slots the mean error is the centered total divided by sample size. -/
theorem meanError_eq (s : Finset I) (hs : s.Nonempty) (x : I → ℝ) (π : Equiv.Perm I) :
    meanError s x π = centeredTotal s x π / s.card := by
  have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp only [meanError, sampleMean, centeredTotal, centered, sum_sub_distrib, sum_const,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h]

/-- A scalar division commutes with finite expectation, including Lean's totalized zero. -/
theorem expect_div (f : Equiv.Perm I → ℝ) (a : ℝ) :
    uniform.expect (fun π ↦ f π / a) = uniform.expect f / a := by
  simp only [expect, smul_eq_mul, ← mul_div_assoc, sum_div]

/-- Exact covariance of sample-mean errors with arbitrary overlap; both samples are nonempty. -/
theorem covariance_means (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty)
    (x y : I → ℝ) (hn : 1 < Fintype.card I) :
    uniform.expect (fun π ↦ meanError s x π * meanError t y π) =
      ((s ∩ t).card / ((s.card : ℝ) * t.card) - 1 / (Fintype.card I : ℝ)) * popCov x y := by
  have h₁ : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have h₂ : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.card_ne_zero
  simp_rw [meanError_eq s hs, meanError_eq t ht, div_mul_div_comm]
  rw [expect_div, covariance_totals s t x y hn]
  field_simp

/-- Exact variance of a nonempty sample mean under finite sampling without replacement. -/
theorem variance_mean (s : Finset I) (hs : s.Nonempty) (x : I → ℝ) (hn : 1 < Fintype.card I) :
    uniform.expect (fun π ↦ meanError s x π ^ 2) =
      (1 / (s.card : ℝ) - 1 / (Fintype.card I : ℝ)) * popCov x x := by
  have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp_rw [sq]
  rw [covariance_means s s hs hs x x hn, inter_self]
  field_simp

/-- Observable sample variance with Bessel correction. -/
def sampleVariance (s : Finset I) (x : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  (∑ i ∈ s, (x (π i) - sampleMean s x π) ^ 2) / (s.card - 1 : ℝ)

omit [DecidableEq I] in
private theorem scatter (s : Finset I) (hs : s.Nonempty) (x : I → ℝ) (π : Equiv.Perm I) :
    sampleVariance s x π =
      ((∑ i ∈ s, centered x (π i) * centered x (π i)) -
        s.card * meanError s x π ^ 2) / (s.card - 1 : ℝ) := by
  have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have e (i : I) : (x (π i) - sampleMean s x π) ^ 2 =
      centered x (π i) * centered x (π i) - centered x (π i) * (2 * meanError s x π)
      + meanError s x π ^ 2 := by
    unfold centered meanError sampleMean
    ring
  unfold sampleVariance
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  have ht : ∑ i ∈ s, centered x (π i) = s.card * meanError s x π := by
    rw [meanError_eq s hs, mul_div_cancel₀ _ h]
    rfl
  rw [ht]
  ring

/-- The Bessel-corrected sample variance is unbiased when at least two slots are drawn. -/
theorem sampleVariance_unbiased (s : Finset I) (hs : 1 < s.card) (x : I → ℝ) :
    uniform.expect (sampleVariance s x) = popCov x x := by
  have hn := lt_of_lt_of_le hs (card_le_univ s)
  have hN : (1 : ℝ) < Fintype.card I := by exact_mod_cast hn
  have hS : (1 : ℝ) < s.card := by exact_mod_cast hs
  have h₀ : (s.card : ℝ) ≠ 0 := by linarith
  have h₁ : (s.card : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (Fintype.card I : ℝ) ≠ 0 := by linarith
  have h₃ : (Fintype.card I : ℝ) - 1 ≠ 0 := by linarith
  have hne : s.Nonempty := card_pos.mp (by omega)
  have hdiag (i : I) : pair x x i i = (∑ j, centered x j * centered x j) / Fintype.card I :=
    (eq_div_iff h₂).mpr (diagonal x x i)
  have ht : uniform.expect (fun π : Equiv.Perm I ↦
      ∑ i ∈ s, centered x (π i) * centered x (π i)) =
      s.card * ((∑ j, centered x j * centered x j) / Fintype.card I) := by
    simp only [expect, smul_eq_mul, mul_sum]
    rw [sum_comm]
    change ∑ i ∈ s, pair x x i i = _
    simp_rw [hdiag, sum_const, nsmul_eq_mul]
  rw [show sampleVariance s x = _ from funext (scatter s hne x), expect_div,
    expect_sub, ht, show uniform.expect (fun π ↦ (s.card : ℝ) * meanError s x π ^ 2) =
      (s.card : ℝ) * uniform.expect (fun π ↦ meanError s x π ^ 2) from
        uniform.expect_smul _ (fun π ↦ meanError s x π ^ 2), variance_mean s hne x hn]
  unfold popCov
  field_simp
  ring

end MathEconLib.Probability.FinDist.Permutation
