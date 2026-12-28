/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Finite KL divergence through the public import

Compile-time pins for the support-safe Kullback–Leibler API of
`MathEconLib.Probability.FinDist.KullbackLeibler`, reached only through the public root
`MathEconLib`. The examples record the binary closed form, strict positivity, the exact zero
case with a zero-mass atom, the off-support falsifier, the indiscrete-`Bool` measure-bridge
boundary, and Gibbs attainment.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MeasureTheory
open scoped ENNReal

variable {α : Type*} [Fintype α]

/-! ### Public-import pins -/

example (d : FinDist α) {a : α} : a ∈ d.support ↔ 0 < d.pmf a :=
  FinDist.mem_support d

example (d : FinDist α) {a : α} : a ∉ d.support ↔ d.pmf a = 0 :=
  FinDist.not_mem_support d

example (q d : FinDist α) :
    q.support ⊆ d.support ↔ ∀ a, d.pmf a = 0 → q.pmf a = 0 :=
  FinDist.support_subset_iff q d

example (q d : FinDist α) (h : q.support ⊆ d.support) :
    FinDist.klDivReal q d h = ∑ a, q.pmf a * Real.log (q.pmf a / d.pmf a) :=
  FinDist.klDivReal_eq_sum q d h

example {q d : FinDist α} (h : ¬ q.support ⊆ d.support) : FinDist.klDiv q d = ⊤ :=
  FinDist.klDiv_of_not_support_subset h

example {q d : FinDist α} (h : q.support ⊆ d.support) :
    FinDist.klDiv q d = ENNReal.ofReal (FinDist.klDivReal q d h) :=
  FinDist.klDiv_eq_ofReal h

example (d : FinDist α) : FinDist.klDivReal d d (Finset.Subset.refl _) = 0 :=
  FinDist.klDivReal_self d

example (d : FinDist α) : FinDist.klDiv d d = 0 :=
  FinDist.klDiv_self d

example (q d : FinDist α) (h : q.support ⊆ d.support) : 0 ≤ FinDist.klDivReal q d h :=
  FinDist.klDivReal_nonneg q d h

example (q d : FinDist α) (h : q.support ⊆ d.support) :
    FinDist.klDivReal q d h = 0 ↔ q = d :=
  FinDist.klDivReal_eq_zero_iff q d h

example (q d : FinDist α) : FinDist.klDiv q d ≠ ⊤ ↔ q.support ⊆ d.support :=
  FinDist.klDiv_ne_top_iff q d

example (q d : FinDist α) : FinDist.klDiv q d = 0 ↔ q = d :=
  FinDist.klDiv_eq_zero_iff q d

example (d : FinDist α) (f : α → ℝ) : 0 < d.expect (fun a ↦ Real.exp (f a)) :=
  FinDist.expect_exp_pos d f

example (d : FinDist α) (f : α → ℝ) (a : α) :
    (FinDist.tilt d f).pmf a =
      d.pmf a * Real.exp (f a) / d.expect (fun b ↦ Real.exp (f b)) :=
  FinDist.tilt_pmf d f a

example (d : FinDist α) (f : α → ℝ) : (FinDist.tilt d f).support = d.support :=
  FinDist.support_tilt d f

example (d : FinDist α) (f : α → ℝ) : (FinDist.tilt d f).support ⊆ d.support :=
  FinDist.support_tilt_subset d f

example {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ) :
    q.support ⊆ (FinDist.tilt d f).support :=
  FinDist.support_subset_tilt h f

example {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ) :
    FinDist.klDivReal q (FinDist.tilt d f) (FinDist.support_subset_tilt h f) =
      FinDist.klDivReal q d h - q.expect f +
        Real.log (d.expect fun a ↦ Real.exp (f a)) :=
  FinDist.klDivReal_tilt h f

example {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ) :
    q.expect f ≤ FinDist.klDivReal q d h +
      Real.log (d.expect fun a ↦ Real.exp (f a)) :=
  FinDist.expect_le_klDivReal_add_log_expect_exp h f

example (d : FinDist α) (f : α → ℝ) :
    (FinDist.tilt d f).expect f -
        FinDist.klDivReal (FinDist.tilt d f) d (FinDist.support_tilt_subset d f) =
      Real.log (d.expect fun a ↦ Real.exp (f a)) :=
  FinDist.tilt_expect_sub_klDivReal d f

example (d : FinDist α) (f : α → ℝ) :
    IsGreatest
      { r : ℝ | ∃ (q : FinDist α) (h : q.support ⊆ d.support),
          r = q.expect f - FinDist.klDivReal q d h }
      (Real.log (d.expect fun a ↦ Real.exp (f a))) :=
  FinDist.isGreatest_donskerVaradhan d f

example {q d : FinDist α} (h : q.support ⊆ d.support) (f : α → ℝ)
    (heq : q.expect f - FinDist.klDivReal q d h =
      Real.log (d.expect fun a ↦ Real.exp (f a))) :
    q = FinDist.tilt d f :=
  FinDist.eq_tilt_of_donskerVaradhan_eq h f heq

section Measure

variable [MeasurableSpace α] [MeasurableSingletonClass α]

example (d : FinDist α) (a : α) : d.toMeasure {a} = ENNReal.ofReal (d.pmf a) :=
  FinDist.toMeasure_singleton d a

example (q d : FinDist α) : q.toMeasure ≪ d.toMeasure ↔ q.support ⊆ d.support :=
  FinDist.toMeasure_absolutelyContinuous_iff q d

example {q d : FinDist α} (h : q.support ⊆ d.support) :
    q.toMeasure =
      d.toMeasure.withDensity (fun a ↦ ENNReal.ofReal (q.pmf a / d.pmf a)) :=
  FinDist.toMeasure_eq_withDensity h

example {d : FinDist α} {f g : α → ℝ} (hae : f =ᵐ[d.toMeasure] g) {a : α}
    (ha : 0 < d.pmf a) : f a = g a :=
  FinDist.eq_of_ae_eq_of_toMeasure_pos hae ha

example {q d : FinDist α} (h : q.support ⊆ d.support) {a : α} (ha : 0 < q.pmf a) :
    llr q.toMeasure d.toMeasure a = Real.log (q.pmf a / d.pmf a) :=
  FinDist.llr_toMeasure_eq h ha

example (q d : FinDist α) :
    InformationTheory.klDiv q.toMeasure d.toMeasure = FinDist.klDiv q d :=
  FinDist.klDiv_toMeasure q d

end Measure

/-! ### Binary closed form, positivity, zeros, and the off-support falsifier -/

lemma support_pure_true_subset_uniform :
    (FinDist.pure true).support ⊆ (FinDist.uniform : FinDist Bool).support := by
  intro a ha
  rw [FinDist.support_pure, Finset.mem_singleton] at ha
  subst ha
  rw [FinDist.mem_support, FinDist.uniform_pmf, Fintype.card_bool]
  norm_num

/-- Binary closed form: the divergence of a point mass from the fair coin is `log 2` nats. -/
example :
    FinDist.klDivReal (FinDist.pure true) FinDist.uniform
      support_pure_true_subset_uniform = Real.log 2 := by
  simp only [FinDist.klDivReal, Fintype.sum_bool, FinDist.pure_pmf, FinDist.uniform_pmf,
    Fintype.card_bool]
  norm_num

/-- Distinct in-support laws have strictly positive divergence. -/
example :
    0 < FinDist.klDivReal (FinDist.pure true) FinDist.uniform
      support_pure_true_subset_uniform := by
  rw [show FinDist.klDivReal (FinDist.pure true) FinDist.uniform
      support_pure_true_subset_uniform = Real.log 2 from ?_]
  · exact Real.log_pos (by norm_num)
  · simp only [FinDist.klDivReal, Fintype.sum_bool, FinDist.pure_pmf, FinDist.uniform_pmf,
      Fintype.card_bool]
    norm_num

/-- A point mass on `Fin 3` has two zero-mass atoms, and its self-divergence is still zero. -/
example : (FinDist.pure (0 : Fin 3)).pmf 1 = 0 ∧
    (FinDist.pure (0 : Fin 3)).pmf 2 = 0 ∧
    FinDist.klDiv (FinDist.pure (0 : Fin 3)) (FinDist.pure 0) = 0 := by
  refine ⟨FinDist.pure_pmf_of_ne (by decide), FinDist.pure_pmf_of_ne (by decide),
    FinDist.klDiv_self _⟩

/-- An impossible posterior is infinitely far from the prior, never free. -/
example : FinDist.klDiv (FinDist.pure true) (FinDist.pure false) = ⊤ := by
  refine FinDist.klDiv_of_not_support_subset ?_
  intro h
  have : true ∈ (FinDist.pure false).support :=
    h (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
  rw [FinDist.support_pure, Finset.mem_singleton] at this
  cases this

/-- The same off-support pair is infinite under Mathlib's measure-level divergence. -/
example :
    InformationTheory.klDiv (FinDist.pure true).toMeasure (FinDist.pure false).toMeasure =
      ⊤ := by
  rw [FinDist.klDiv_toMeasure]
  refine FinDist.klDiv_of_not_support_subset ?_
  intro h
  have : true ∈ (FinDist.pure false).support :=
    h (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
  rw [FinDist.support_pure, Finset.mem_singleton] at this
  cases this

/-- On the indiscrete measurable space, the two point masses induce the same measure, so
Mathlib's divergence vanishes, while `FinDist.klDiv` remains infinite. This is why
`klDiv_toMeasure` requires `[MeasurableSingletonClass α]`. -/
example :
    @FinDist.toMeasure Bool _ ⊥ (FinDist.pure true) =
        @FinDist.toMeasure Bool _ ⊥ (FinDist.pure false) ∧
      @InformationTheory.klDiv Bool ⊥
          (@FinDist.toMeasure Bool _ ⊥ (FinDist.pure true))
          (@FinDist.toMeasure Bool _ ⊥ (FinDist.pure false)) = 0 ∧
      FinDist.klDiv (FinDist.pure true) (FinDist.pure false) = ⊤ := by
  have hμ :
      @FinDist.toMeasure Bool _ ⊥ (FinDist.pure true) =
        @FinDist.toMeasure Bool _ ⊥ (FinDist.pure false) := by
    refine @Measure.ext Bool ⊥ _ _ fun s hs ↦ ?_
    rcases (MeasurableSpace.measurableSet_bot_iff (s := s)).1 hs with rfl | rfl
    · simp
    · rw [@measure_univ Bool ⊥ _ (@FinDist.instIsProbabilityMeasureToMeasure Bool _ ⊥ _),
        @measure_univ Bool ⊥ _ (@FinDist.instIsProbabilityMeasureToMeasure Bool _ ⊥ _)]
  refine ⟨hμ, ?_, ?_⟩
  · rw [hμ]
    exact @InformationTheory.klDiv_self Bool ⊥ _ _
  · refine FinDist.klDiv_of_not_support_subset ?_
    intro h
    have : true ∈ (FinDist.pure false).support :=
      h (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
    rw [FinDist.support_pure, Finset.mem_singleton] at this
    cases this

/-! ### Gibbs attainment -/

/-- On the fair coin, the exponential tilt attains the Donsker–Varadhan bound. -/
example (f : Bool → ℝ) :
    ((FinDist.uniform : FinDist Bool).tilt f).expect f -
        FinDist.klDivReal ((FinDist.uniform : FinDist Bool).tilt f) FinDist.uniform
          (FinDist.support_tilt_subset _ f) =
      Real.log ((FinDist.uniform : FinDist Bool).expect fun a ↦ Real.exp (f a)) :=
  FinDist.tilt_expect_sub_klDivReal _ f
