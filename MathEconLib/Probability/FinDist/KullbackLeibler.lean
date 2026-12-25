/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kullback–Leibler divergence on finite distributions

The Kullback–Leibler divergence of a posterior `q` from a prior `d` is finite only when every
outcome charged by `q` is charged by `d`. The real-valued sum
`∑ a, q.pmf a * log (q.pmf a / d.pmf a)` is therefore exposed only under the support hypothesis
`q.support ⊆ d.support`. Without that guard, Lean's totalizations `x / 0 = 0` and `log 0 = 0`
would assign the real value `0` to an impossible posterior. The canonical divergence
`FinDist.klDiv` takes values in `ℝ≥0∞` and returns `⊤` off support.

Natural logarithms are used throughout, so the divergence is measured in nats. Gibbs' inequality
gives nonnegativity, and the divergence vanishes exactly when the two distributions agree,
including distributions with zero-mass outcomes. Exponential tilting produces the Gibbs optimizer
of the Donsker–Varadhan variational formula, with exact attainment and uniqueness on the support
of the prior.

The Mathlib bridge identifies finite-distribution absolute continuity with support inclusion and
identifies `FinDist.klDiv` with `InformationTheory.klDiv` on the induced measures.

Statement shapes for the small `Law → FinDist` port were informed by the finite-probability
divergence library in
[`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes/tree/main/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Divergence)
(MIT/CC0). Proofs are written directly on `FinDist`.

## Main definitions

* `FinDist.klDivReal`: Finite KL divergence, available only under `q.support ⊆ d.support`.
* `FinDist.klDiv`: Extended-valued KL divergence, equal to `⊤` off support.
* `FinDist.tilt`: Exponential tilt of a finite distribution, the Gibbs optimizer.

## Main statements

* `FinDist.klDiv_of_not_support_subset`: Off-support divergence is `⊤`.
* `FinDist.klDiv_eq_ofReal`: On support, the extended divergence is the finite divergence.
* `FinDist.klDiv_ne_top_iff`: The divergence is finite exactly on support.
* `FinDist.klDivReal_nonneg`: Gibbs' inequality.
* `FinDist.klDivReal_eq_zero_iff`, `FinDist.klDiv_eq_zero_iff`: Exact zero cases.
* `FinDist.support_tilt`: Tilting preserves support.
* `FinDist.expect_le_klDivReal_add_log_expect_exp`: Donsker–Varadhan inequality.
* `FinDist.tilt_expect_sub_klDivReal`: Exact attainment at the Gibbs optimizer.
* `FinDist.isGreatest_donskerVaradhan`: The Gibbs value is the greatest Donsker–Varadhan value.
* `FinDist.toMeasure_absolutelyContinuous_iff`: Absolute continuity is support inclusion.
* `FinDist.klDiv_toMeasure`: Agreement with Mathlib's measure-level divergence.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.3.
* M. D. Donsker and S. R. S. Varadhan, "Asymptotic evaluation of certain Markov process
  expectations for large time, I", *Communications on Pure and Applied Mathematics* **28** (1975).

## Tags

Kullback–Leibler, KL divergence, Gibbs inequality, Donsker–Varadhan, exponential tilt, support
-/

@[expose] public section

open BigOperators Real MeasureTheory
open scoped ENNReal

namespace MathEconLib.Probability

namespace FinDist

variable {α : Type*} [Fintype α]

/-! ### Support membership -/

/-- An outcome lies in the support exactly when it has positive probability. -/
lemma mem_support (d : FinDist α) {a : α} : a ∈ d.support ↔ 0 < d.pmf a := by
  simp [support]

/-- An outcome lies outside the support exactly when it has probability zero. -/
lemma not_mem_support (d : FinDist α) {a : α} : a ∉ d.support ↔ d.pmf a = 0 := by
  rw [mem_support, not_lt]
  exact ⟨fun h ↦ le_antisymm h (d.nonneg a), fun h ↦ h ▸ le_rfl⟩

/-- Support inclusion is the vanishing of posterior mass wherever the prior vanishes. -/
lemma support_subset_iff (q d : FinDist α) :
    q.support ⊆ d.support ↔ ∀ a, d.pmf a = 0 → q.pmf a = 0 := by
  constructor
  · intro h a hd
    exact (not_mem_support q).1 fun hq ↦ (not_mem_support d).2 hd (h hq)
  · intro h a ha
    refine (mem_support d).2 (lt_of_le_of_ne (d.nonneg a) fun hd ↦ ?_)
    exact ((mem_support q).1 ha).ne' (h a hd.symm)

/-! ### Finite and extended KL divergence -/

/-- Finite Kullback–Leibler divergence of `q` from `d`, in nats. The support hypothesis
`q.support ⊆ d.support` is required: without it the sum can evaluate to `0` on an impossible
posterior through the totalizations `x / 0 = 0` and `log 0 = 0`. -/
noncomputable def klDivReal (q d : FinDist α) (_h : q.support ⊆ d.support) : ℝ :=
  ∑ a, q.pmf a * Real.log (q.pmf a / d.pmf a)

/-- Canonical Kullback–Leibler divergence of `q` from `d`, valued in `ℝ≥0∞`. The value is `⊤`
whenever `q` charges an outcome that `d` does not. -/
noncomputable def klDiv (q d : FinDist α) : ℝ≥0∞ :=
  open scoped Classical in
  if h : q.support ⊆ d.support then ENNReal.ofReal (klDivReal q d h) else ⊤

/-- The finite divergence is the probability-weighted sum of log-likelihood ratios. -/
lemma klDivReal_eq_sum (q d : FinDist α) (h : q.support ⊆ d.support) :
    klDivReal q d h = ∑ a, q.pmf a * Real.log (q.pmf a / d.pmf a) :=
  rfl

/-- Off support, the extended divergence is infinite. -/
lemma klDiv_of_not_support_subset {q d : FinDist α} (h : ¬ q.support ⊆ d.support) :
    klDiv q d = ⊤ := by
  classical
  simp [klDiv, h]

/-- On support, the extended divergence is the finite divergence. -/
lemma klDiv_eq_ofReal {q d : FinDist α} (h : q.support ⊆ d.support) :
    klDiv q d = ENNReal.ofReal (klDivReal q d h) := by
  classical
  simp [klDiv, h]

/-- Each summand of the finite divergence dominates the corresponding mass difference. -/
lemma sub_pmf_le_klDivReal_term {q d : FinDist α} (h : q.support ⊆ d.support) (a : α) :
    q.pmf a - d.pmf a ≤ q.pmf a * Real.log (q.pmf a / d.pmf a) := by
  rcases eq_or_lt_of_le (q.nonneg a) with hq | hq
  · have hq0 : q a = 0 := hq.symm
    simp [hq0]
  · have hd : 0 < d.pmf a := (mem_support d).1 (h ((mem_support q).2 hq))
    have hratio : 0 < d.pmf a / q.pmf a := div_pos hd hq
    have hlog : Real.log (d.pmf a / q.pmf a) ≤ d.pmf a / q.pmf a - 1 :=
      Real.log_le_sub_one_of_pos hratio
    have hmul := mul_le_mul_of_nonneg_left hlog hq.le
    have hcancel : q.pmf a * (d.pmf a / q.pmf a - 1) = d.pmf a - q.pmf a := by
      field_simp [hq.ne']
    have hflip : Real.log (q.pmf a / d.pmf a) = -Real.log (d.pmf a / q.pmf a) := by
      rw [← Real.log_inv, inv_div]
    rw [hflip, mul_neg]
    linarith

/-- Equality in the termwise Gibbs bound holds exactly when the two masses agree. -/
lemma klDivReal_term_eq_sub_iff {q d : FinDist α} (h : q.support ⊆ d.support) (a : α) :
    q.pmf a * Real.log (q.pmf a / d.pmf a) = q.pmf a - d.pmf a ↔ q.pmf a = d.pmf a := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le (q.nonneg a) with hq | hq
    · have hq0 : q a = 0 := hq.symm
      have hd0 : d a = 0 := by
        simp [hq0] at heq
        linarith
      simp [hq0, hd0]
    · have hd : 0 < d.pmf a := (mem_support d).1 (h ((mem_support q).2 hq))
      have hratio : 0 < d.pmf a / q.pmf a := div_pos hd hq
      have hflip : Real.log (q.pmf a / d.pmf a) = -Real.log (d.pmf a / q.pmf a) := by
        rw [← Real.log_inv, inv_div]
      have hlog : Real.log (d.pmf a / q.pmf a) = d.pmf a / q.pmf a - 1 := by
        have hmul : q.pmf a * Real.log (d.pmf a / q.pmf a) = d.pmf a - q.pmf a := by
          rw [hflip, mul_neg] at heq
          linarith
        have hcancel : q.pmf a * (d.pmf a / q.pmf a - 1) = d.pmf a - q.pmf a := by
          field_simp [hq.ne']
        exact mul_left_cancel₀ hq.ne' (hmul.trans hcancel.symm)
      by_cases hne : d.pmf a / q.pmf a = 1
      · exact ((div_eq_one_iff_eq hq.ne').1 hne).symm
      · exact (Real.log_lt_sub_one_of_pos hratio hne).ne hlog |>.elim
  · intro heq
    have : q a = d a := heq
    simp [this, Real.log_div_self]

/-- The finite divergence of a distribution from itself is zero, including when some outcomes
have mass zero. -/
lemma klDivReal_self (d : FinDist α) : klDivReal d d (Finset.Subset.refl _) = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Real.log_div_self, mul_zero]

/-- The extended divergence of a distribution from itself is zero. -/
lemma klDiv_self (d : FinDist α) : klDiv d d = 0 := by
  rw [klDiv_eq_ofReal (Finset.Subset.refl _), klDivReal_self, ENNReal.ofReal_zero]

/-- **Gibbs' inequality**: the finite KL divergence is nonnegative. -/
lemma klDivReal_nonneg (q d : FinDist α) (h : q.support ⊆ d.support) :
    0 ≤ klDivReal q d h := by
  have hsum : ∑ a, (q.pmf a - d.pmf a) ≤ klDivReal q d h :=
    Finset.sum_le_sum fun a _ ↦ sub_pmf_le_klDivReal_term h a
  have hzero : ∑ a, (q.pmf a - d.pmf a) = 0 := by
    rw [Finset.sum_sub_distrib, q.sum_one, d.sum_one, sub_self]
  linarith

/-- The finite KL divergence vanishes exactly when the two distributions agree. -/
lemma klDivReal_eq_zero_iff (q d : FinDist α) (h : q.support ⊆ d.support) :
    klDivReal q d h = 0 ↔ q = d := by
  constructor
  · intro h0
    have hsum : ∑ a, (q.pmf a * Real.log (q.pmf a / d.pmf a) - (q.pmf a - d.pmf a)) = 0 := by
      rw [Finset.sum_sub_distrib, ← klDivReal_eq_sum q d h, h0, Finset.sum_sub_distrib,
        q.sum_one, d.sum_one, sub_self, sub_self]
    have hnonneg : ∀ a ∈ Finset.univ,
        0 ≤ q.pmf a * Real.log (q.pmf a / d.pmf a) - (q.pmf a - d.pmf a) :=
      fun a _ ↦ sub_nonneg.2 (sub_pmf_le_klDivReal_term h a)
    refine FinDist.ext q d fun a ↦ ?_
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum a (Finset.mem_univ a)
    exact (klDivReal_term_eq_sub_iff h a).1 (sub_eq_zero.1 hterm)
  · intro hqd
    subst hqd
    exact klDivReal_self q

/-- The extended KL divergence is finite exactly when the posterior is supported on the prior. -/
lemma klDiv_ne_top_iff (q d : FinDist α) : klDiv q d ≠ ⊤ ↔ q.support ⊆ d.support := by
  constructor
  · intro h
    by_contra hsub
    exact h (klDiv_of_not_support_subset hsub)
  · intro h
    rw [klDiv_eq_ofReal h]
    exact ENNReal.ofReal_ne_top

/-- The extended KL divergence vanishes exactly when the two distributions agree. -/
lemma klDiv_eq_zero_iff (q d : FinDist α) : klDiv q d = 0 ↔ q = d := by
  constructor
  · intro h0
    have hne : klDiv q d ≠ ⊤ := by simp [h0]
    have hsub := (klDiv_ne_top_iff q d).1 hne
    rw [klDiv_eq_ofReal hsub, ENNReal.ofReal_eq_zero] at h0
    exact (klDivReal_eq_zero_iff q d hsub).1 (le_antisymm h0 (klDivReal_nonneg q d hsub))
  · intro h
    subst h
    exact klDiv_self q

/-! ### Exponential tilting -/

/-- The exponential moment of a real function under a finite distribution is positive. -/
lemma expect_exp_pos (d : FinDist α) (f : α → ℝ) :
    0 < d.expect (fun a ↦ Real.exp (f a)) := by
  obtain ⟨a, ha⟩ := d.exists_pmf_pos
  have hle : d.pmf a * Real.exp (f a) ≤ d.expect (fun b ↦ Real.exp (f b)) := by
    rw [expect_eq_sum]
    exact Finset.single_le_sum
      (fun b _ ↦ mul_nonneg (d.nonneg b) (Real.exp_pos _).le) (Finset.mem_univ a)
  exact (mul_pos ha (Real.exp_pos _)).trans_le hle

/-- Exponential tilt of `d` by `f`: the Gibbs distribution with masses proportional to
`d.pmf a * exp (f a)`. -/
noncomputable def tilt (d : FinDist α) (f : α → ℝ) : FinDist α :=
  ⟨fun a ↦ d.pmf a * Real.exp (f a) / d.expect (fun b ↦ Real.exp (f b)),
    fun a ↦ div_nonneg (mul_nonneg (d.nonneg a) (Real.exp_pos _).le) (expect_exp_pos d f).le,
    by
      have hZ := (expect_exp_pos d f).ne'
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      have hsum : ∑ a, d.pmf a * Real.exp (f a) = d.expect (fun b ↦ Real.exp (f b)) := by
        simp [expect, smul_eq_mul]
      rw [hsum, mul_inv_cancel₀ hZ]⟩

/-- The tilted mass is the prior mass reweighted by `exp (f a)` and normalized. -/
lemma tilt_pmf (d : FinDist α) (f : α → ℝ) (a : α) :
    (tilt d f).pmf a = d.pmf a * Real.exp (f a) / d.expect (fun b ↦ Real.exp (f b)) :=
  rfl

/-- Exponential tilting preserves support. -/
lemma support_tilt (d : FinDist α) (f : α → ℝ) : (tilt d f).support = d.support := by
  ext a
  simp only [mem_support, tilt_pmf]
  constructor
  · intro h
    have hZ := expect_exp_pos d f
    have : 0 < d.pmf a * Real.exp (f a) := (div_pos_iff_of_pos_right hZ).1 h
    exact pos_of_mul_pos_left this (Real.exp_pos _).le
  · intro h
    exact div_pos (mul_pos h (Real.exp_pos _)) (expect_exp_pos d f)

/-- The support of a tilt is contained in the support of the prior. -/
lemma support_tilt_subset (d : FinDist α) (f : α → ℝ) : (tilt d f).support ⊆ d.support :=
  (support_tilt d f).le

/-- A posterior supported on the prior is supported on every tilt of the prior. -/
lemma support_subset_tilt {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ) :
    q.support ⊆ (tilt d f).support :=
  h.trans_eq (support_tilt d f).symm

/-! ### Donsker–Varadhan -/

/-- Change of measure from a prior to its exponential tilt. -/
lemma klDivReal_tilt {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ) :
    klDivReal q (tilt d f) (support_subset_tilt h f) =
      klDivReal q d h - q.expect f + Real.log (d.expect fun a ↦ Real.exp (f a)) := by
  have hZ := expect_exp_pos d f
  have hsum :
      ∑ a, q.pmf a * Real.log (q.pmf a / (tilt d f).pmf a) =
        ∑ a, q.pmf a * Real.log (q.pmf a / d.pmf a) - ∑ a, q.pmf a * f a +
          ∑ a, q.pmf a * Real.log (d.expect fun b ↦ Real.exp (f b)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_lt_of_le (q.nonneg a) with hq | hq
    · have hq0 : q a = 0 := hq.symm
      simp [hq0]
    · have hd : 0 < d.pmf a := (mem_support d).1 (h ((mem_support q).2 hq))
      have ht : 0 < (tilt d f).pmf a :=
        (mem_support _).1 ((support_subset_tilt h f) ((mem_support q).2 hq))
      change q.pmf a * Real.log (q.pmf a / (tilt d f).pmf a) = _
      rw [Real.log_div hq.ne' ht.ne', Real.log_div hq.ne' hd.ne', tilt_pmf,
        Real.log_div (mul_pos hd (Real.exp_pos _)).ne' hZ.ne',
        Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  simp only [klDivReal_eq_sum, hsum]
  have hexpect : q.expect f = ∑ a, q.pmf a * f a := by
    simp [expect, smul_eq_mul]
  rw [hexpect, ← Finset.sum_mul, q.sum_one, one_mul]

/-- **Donsker–Varadhan inequality**: for every posterior supported on the prior,
`E_q[f] ≤ KL(q ‖ d) + log E_d[exp f]`. -/
lemma expect_le_klDivReal_add_log_expect_exp {q d : FinDist α} (h : q.support ⊆ d.support)
    (f : α → ℝ) :
    q.expect f ≤ klDivReal q d h + Real.log (d.expect fun a ↦ Real.exp (f a)) := by
  have hkl := klDivReal_nonneg q (tilt d f) (support_subset_tilt h f)
  rw [klDivReal_tilt h f] at hkl
  linarith

/-- The Donsker–Varadhan bound is attained at the exponential tilt. -/
lemma tilt_expect_sub_klDivReal (d : FinDist α) (f : α → ℝ) :
    (tilt d f).expect f - klDivReal (tilt d f) d (support_tilt_subset d f) =
      Real.log (d.expect fun a ↦ Real.exp (f a)) := by
  have h := klDivReal_tilt (q := tilt d f) (support_tilt_subset d f) f
  have hself : klDivReal (tilt d f) (tilt d f) (support_subset_tilt (support_tilt_subset d f) f) =
      0 := by
    simp [klDivReal, Real.log_div_self]
  linarith

/-- The logarithm of the exponential moment is the greatest Donsker–Varadhan value among
posteriors supported on the prior. -/
lemma isGreatest_donskerVaradhan (d : FinDist α) (f : α → ℝ) :
    IsGreatest
      { r : ℝ | ∃ (q : FinDist α) (h : q.support ⊆ d.support),
          r = q.expect f - klDivReal q d h }
      (Real.log (d.expect fun a ↦ Real.exp (f a))) := by
  refine ⟨⟨tilt d f, support_tilt_subset d f, (tilt_expect_sub_klDivReal d f).symm⟩, ?_⟩
  rintro r ⟨q, h, rfl⟩
  have := expect_le_klDivReal_add_log_expect_exp h f
  linarith

/-- The exponential tilt is the unique maximizer of the Donsker–Varadhan objective among
posteriors supported on the prior. -/
lemma eq_tilt_of_donskerVaradhan_eq {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ)
    (heq : q.expect f - klDivReal q d h =
      Real.log (d.expect fun a ↦ Real.exp (f a))) :
    q = tilt d f := by
  have hkl : klDivReal q (tilt d f) (support_subset_tilt h f) = 0 := by
    rw [klDivReal_tilt h f]
    linarith
  exact (klDivReal_eq_zero_iff q (tilt d f) (support_subset_tilt h f)).1 hkl

/-! ### Mathlib measure bridge -/

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The measure of a singleton under a finite distribution is its probability mass. -/
lemma toMeasure_singleton (d : FinDist α) (a : α) :
    d.toMeasure {a} = ENNReal.ofReal (d.pmf a) := by
  rw [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  rfl

/-- Absolute continuity of the induced measures is support inclusion of the finite distributions. -/
lemma toMeasure_absolutelyContinuous_iff (q d : FinDist α) :
    q.toMeasure ≪ d.toMeasure ↔ q.support ⊆ d.support := by
  constructor
  · intro hac
    rw [support_subset_iff]
    intro a hd
    have hd0 : d.toMeasure {a} = 0 := by
      rw [toMeasure_singleton, hd, ENNReal.ofReal_zero]
    have hq0 : q.toMeasure {a} = 0 := hac hd0
    rw [toMeasure_singleton, ENNReal.ofReal_eq_zero] at hq0
    exact le_antisymm hq0 (q.nonneg a)
  · intro h s hs
    rw [toMeasure, PMF.toMeasure_apply_eq_tsum, tsum_fintype]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a ∈ s
    · have hda : d.toMeasure {a} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.2 ha) hs
      have hd : d.pmf a = 0 := by
        rw [toMeasure_singleton, ENNReal.ofReal_eq_zero] at hda
        exact le_antisymm hda (d.nonneg a)
      have hq : q.pmf a = 0 := (support_subset_iff q d).1 h a hd
      rw [Set.indicator_of_mem ha]
      change ENNReal.ofReal (q.pmf a) = 0
      rw [hq, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem ha]

/-- On support, the induced posterior is the prior weighted by the likelihood ratio. -/
lemma toMeasure_eq_withDensity {q d : FinDist α} (h : q.support ⊆ d.support) :
    q.toMeasure =
      d.toMeasure.withDensity (fun a ↦ ENNReal.ofReal (q.pmf a / d.pmf a)) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [toMeasure_singleton, withDensity_apply _ (measurableSet_singleton a),
    lintegral_singleton, toMeasure_singleton]
  by_cases hd : d.pmf a = 0
  · have hq : q.pmf a = 0 := (support_subset_iff q d).1 h a hd
    change ENNReal.ofReal (q.pmf a) =
      ENNReal.ofReal (q.pmf a / d.pmf a) * ENNReal.ofReal (d.pmf a)
    rw [hq, hd]
    simp
  · have hdpos : 0 < d.pmf a := lt_of_le_of_ne (d.nonneg a) (Ne.symm hd)
    change ENNReal.ofReal (q.pmf a) =
      ENNReal.ofReal (q.pmf a / d.pmf a) * ENNReal.ofReal (d.pmf a)
    rw [ENNReal.ofReal_div_of_pos hdpos, ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hdpos)
      ENNReal.ofReal_ne_top]

/-- An almost-everywhere equality of functions holds at every atom of positive mass. -/
lemma eq_of_ae_eq_of_toMeasure_pos {d : FinDist α} {f g : α → ℝ}
    (hae : f =ᵐ[d.toMeasure] g) {a : α} (ha : 0 < d.pmf a) : f a = g a := by
  have hpos : d.toMeasure {a} ≠ 0 := by
    rw [toMeasure_singleton]
    exact ENNReal.ofReal_ne_zero_iff.2 ha
  by_contra hne
  have hsub : {a} ⊆ {x | f x ≠ g x} := fun x hx ↦ by
    subst hx
    exact hne
  exact hpos (measure_mono_null hsub (ae_iff.1 hae))

/-- The log-likelihood ratio of the induced measures agrees with the finite log-ratio on the
posterior support. -/
lemma llr_toMeasure_eq {q d : FinDist α} (h : q.support ⊆ d.support) {a : α}
    (ha : 0 < q.pmf a) :
    llr q.toMeasure d.toMeasure a = Real.log (q.pmf a / d.pmf a) := by
  have hd : 0 < d.pmf a := (mem_support d).1 (h ((mem_support q).2 ha))
  have hdens : Measurable fun b : α ↦ ENNReal.ofReal (q.pmf b / d.pmf b) :=
    Measurable.of_discrete
  have hrn : q.toMeasure.rnDeriv d.toMeasure =ᵐ[d.toMeasure]
      fun b ↦ ENNReal.ofReal (q.pmf b / d.pmf b) := by
    simpa [toMeasure_eq_withDensity h] using
      Measure.rnDeriv_withDensity d.toMeasure hdens
  have hac := (toMeasure_absolutelyContinuous_iff q d).2 h
  have hrn_q : q.toMeasure.rnDeriv d.toMeasure =ᵐ[q.toMeasure]
      fun b ↦ ENNReal.ofReal (q.pmf b / d.pmf b) :=
    hac.ae_le hrn
  have hae : (fun b ↦ (q.toMeasure.rnDeriv d.toMeasure b).toReal) =ᵐ[q.toMeasure]
      fun b ↦ (ENNReal.ofReal (q.pmf b / d.pmf b)).toReal :=
    hrn_q.fun_comp ENNReal.toReal
  have hratio : 0 ≤ q.pmf a / d.pmf a := div_nonneg (q.nonneg a) hd.le
  have htoReal := eq_of_ae_eq_of_toMeasure_pos hae ha
  rw [llr, htoReal, ENNReal.toReal_ofReal hratio]

/-- Finite-distribution KL divergence agrees with Mathlib's measure-level divergence. -/
lemma klDiv_toMeasure (q d : FinDist α) :
    InformationTheory.klDiv q.toMeasure d.toMeasure = klDiv q d := by
  by_cases h : q.support ⊆ d.support
  · have hac := (toMeasure_absolutelyContinuous_iff q d).2 h
    have hint : Integrable (llr q.toMeasure d.toMeasure) q.toMeasure :=
      integrable_toMeasure q _
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, klDiv_eq_ofReal h]
    have hmass : q.toMeasure.real Set.univ = 1 := by simp
    have hmass' : d.toMeasure.real Set.univ = 1 := by simp
    rw [hmass, hmass']
    simp only [add_sub_cancel_right]
    have hint_eq : ∫ a, llr q.toMeasure d.toMeasure a ∂q.toMeasure = klDivReal q d h := by
      rw [← expect_eq_integral, expect_eq_sum, klDivReal_eq_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_lt_of_le (q.nonneg a) with hq | hq
      · have hq0 : q a = 0 := hq.symm
        simp [hq0]
      · simp [llr_toMeasure_eq h hq, smul_eq_mul]
    rw [hint_eq]
  · have hac : ¬ q.toMeasure ≪ d.toMeasure :=
      mt (toMeasure_absolutelyContinuous_iff q d).1 h
    rw [InformationTheory.klDiv_of_not_ac hac, klDiv_of_not_support_subset h]

end FinDist

end MathEconLib.Probability
