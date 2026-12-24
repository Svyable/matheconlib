/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration for finite economic payoffs

Use the existing finite-distribution-to-measure interface and Mathlib's
Hoeffding and Chernoff lemmas. Bounds only need to hold on the support.

The finite-law moment/tail organization is inspired by Anthropic's
crypto-notes, note 000017, Shared/Probability/Concentration/SubGaussian.lean
(dual MIT/CC0, https://github.com/anthropics/crypto-notes). The proof here
uses MathEconLib's FinDist and Mathlib's existing theorem, not a new Law type.

The variance proxy for a payoff in an interval of width w is (w/2)^2.
At zero width the tail bound is valid but not sharp; no independence or
distributional approximation is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- Event probability depends only on which outcomes the event contains, not on the
decidability instance used to compute it. -/
lemma probEvent_congr (d : FinDist α) {e e' : Set α} [DecidablePred (· ∈ e)]
    [DecidablePred (· ∈ e')] (h : ∀ a, a ∈ e ↔ a ∈ e') :
    d.probEvent e = d.probEvent e' := by
  rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite]
  exact Finset.sum_congr rfl fun a _ => if_congr (h a) rfl rfl

/-- A payoff bounded on the support satisfies the finite Hoeffding
moment bound, with the variance proxy equal to one quarter width squared. -/
theorem expect_exp_centered_le (d : FinDist α) (X : α → ℝ) {l u : ℝ}
    (hX : ∀ a ∈ d.support, l ≤ X a ∧ X a ≤ u) (t : ℝ) :
    d.expect (fun a => Real.exp (t * (X a - d.expect X))) ≤
      Real.exp (((u-l)/2)^2 * t^2 / 2) := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hw : l ≤ u := by
    obtain ⟨a, ha⟩ := d.exists_pmf_pos
    have haS : a ∈ d.support := by simpa [FinDist.support] using ha
    exact (hX a haS).1.trans (hX a haS).2
  have hae : ∀ᵐ a ∂d.toMeasure, X a ∈ Set.Icc l u := by
    rw [MeasureTheory.ae_iff, d.toMeasure_apply (by trivial)]
    suffices hz : d.probEvent {a | ¬ X a ∈ Set.Icc l u} = 0 by
      rw [hz]
      simp
    rw [probEvent_eq_sum_ite]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : X a ∈ Set.Icc l u
    · rw [ite_eq_right (by rw [Set.mem_ofPred_eq]; exact not_not_intro ha)]
    · have hz : d a = 0 := by
        by_contra hne
        have hp : 0 < d.pmf a := lt_of_le_of_ne (d.nonneg a) (Ne.symm hne)
        exact ha (hX a (by simpa [FinDist.support] using hp))
      simp [hz]
  have hg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := d.toMeasure) (X := X) measurable_from_top.aemeasurable hae
  have hm := hg.mgf_le t
  rw [← d.expect_eq_integral X, ProbabilityTheory.mgf, ← d.expect_eq_integral] at hm
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw)] using hm

/-- Exponential Markov bound on a finite real payoff, with an explicit
nonnegative tilting parameter. -/
theorem probEvent_ge_le_exp_moment (d : FinDist α) (X : α → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    d.probEvent {a | z ≤ X a} ≤
      d.expect (fun a => Real.exp (t*X a)) / Real.exp (t*z) := by
  classical
  rw [le_div_iff₀ (Real.exp_pos _), probEvent_eq_sum_ite,
    expect_eq_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [smul_eq_mul]
  by_cases ha : z ≤ X a
  · simp only [Set.mem_ofPred_eq, ha, ite_true]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha ht)) (d.nonneg a)
  · simp only [Set.mem_ofPred_eq, ha, ite_false, zero_mul]
    exact mul_nonneg (d.nonneg a) (Real.exp_pos _).le

/-- A positive deviation from the mean of a bounded finite payoff has a
Gaussian upper-tail bound. The interval width must be positive to optimize
the exponential tilt. -/
theorem probEvent_upper_tail_bounded (d : FinDist α) (X : α → ℝ)
    {l u z : ℝ} (hX : ∀ a ∈ d.support, l ≤ X a ∧ X a ≤ u)
    (hlu : l < u) (hz : 0 ≤ z) :
    d.probEvent {a | z ≤ X a - d.expect X} ≤
      Real.exp (-2*z^2/(u-l)^2) := by
  let c : ℝ := ((u-l)/2)^2
  have hc : 0 < c := by dsimp [c]; positivity
  let t : ℝ := z/c
  have ht : 0 ≤ t := div_nonneg hz hc.le
  calc
    _ ≤ d.expect (fun a => Real.exp (t*(X a-d.expect X))) / Real.exp (t*z) :=
      probEvent_ge_le_exp_moment d (fun a => X a-d.expect X) ht z
    _ ≤ Real.exp (c*t^2/2) / Real.exp (t*z) :=
      div_le_div_of_nonneg_right (expect_exp_centered_le d X hX t) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t,c]
      field_simp
      ring


/-- A policy with nonnegative expected payoff advantage can still lose in
a realized state; this bounds that reversal probability, using only the
support width of the statewise payoff difference. No independence between
the two policies' payoffs is required. -/
theorem probEvent_payoff_reversal_le (d : FinDist α) (X : α → ℝ)
    {l u : ℝ} (hX : ∀ a ∈ d.support, l ≤ X a ∧ X a ≤ u)
    (hlu : l < u) (hmean : 0 ≤ d.expect X) :
    d.probEvent {a | X a ≤ 0} ≤
      Real.exp (-2*(d.expect X)^2/(u-l)^2) := by
  have hneg : d.expect (fun a => -X a) = -d.expect X := by
    simp [expect_eq_sum, Finset.sum_neg_distrib]
  have h := probEvent_upper_tail_bounded d (fun a => -X a)
    (l := -u) (u := -l) (z := d.expect X)
    (fun a ha => ⟨neg_le_neg (hX a ha).2,neg_le_neg (hX a ha).1⟩)
    (neg_lt_neg hlu) hmean
  rw [hneg,show -l - -u = u-l by ring] at h
  have he : ∀ a, a ∈ {a | X a ≤ 0} ↔ a ∈ {a | d.expect X ≤ -X a - -d.expect X} := by
    intro a
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hh <;> linarith
  exact (probEvent_congr d he).trans_le h

end MathEconLib.Probability.FinDist
