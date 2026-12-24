/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLibTest.Fidelity.PoissonSourceSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fidelity ledger for the finite Poisson criterion

Each definition beneath `FinDist.exists_poisson_iff` gets four checked entries,
following the Golden Library verification method (Anthropic and David Jordan,
December 2026):

1. the library definition meets the frozen source tests of `PoissonSourceSpec`;
2. a planted wrong definition of the same type fails those tests;
3. a nondegenerate witness exercises the definition away from point masses and
   constant functions;
4. the theorem's trust is capped by the weakest of these entries
   (`docs/fidelity/poisson-206.yaml`).

The stationarity condition `finMixture μ P = μ` and the Poisson equation are
written inline in the theorem, so they are audited here as specifications too.

One finding is recorded as a theorem: replacing the one-step law by its lazy
version `(μ + μP) / 2` leaves the criterion's statement unchanged, because it only
sees the invariant laws. The one-step tests catch the lazy version; a test suite
built only from invariant laws would not.
-/

namespace MathEconLib.Probability.FinDist.Fidelity

/-! ### Distributions -/

/-- The library's `FinDist` meets the source description of a distribution. -/
theorem findist_meets_source : DistSpec (FinDist S) (fun μ ↦ μ.pmf) where
  nonneg μ i := μ.nonneg i
  total μ := μ.sum_one
  determined μ ν h := FinDist.ext μ ν fun a ↦ congrFun h a
  every_vector p hp hs := ⟨⟨p, hp, hs⟩, rfl⟩

/-- Planted: vectors of mass at most one. -/
abbrev SubProbability : Type := {p : S → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1}

/-- The total-mass test catches sub-probability vectors (the zero vector). -/
theorem subProbability_caught : ¬ DistSpec SubProbability (fun μ ↦ μ.val) := fun h ↦ by
  have h0 := h.total ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩
  simp at h0

/-- Planted: strictly positive masses (the open simplex). -/
abbrev OpenSimplex : Type := {p : S → ℝ // (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

/-- The completeness test catches the open simplex (it has no unit mass). -/
theorem openSimplex_caught : ¬ DistSpec OpenSimplex (fun μ ↦ μ.val) := fun h ↦ by
  obtain ⟨μ, hμ⟩ := h.every_vector (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ by beta_reduce; split_ifs <;> norm_num) (by simp)
  have h1 := μ.2.1 1
  rw [hμ] at h1
  have h10 : (1 : S) ≠ 0 := by decide
  simp [h10] at h1

/-- Masses `(1/6, 1/3, 1/2)`. -/
noncomputable def skewLaw : FinDist S :=
  ⟨![1 / 6, 1 / 3, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_three]⟩

theorem skewLaw_pmf : skewLaw.pmf = ![1 / 6, 1 / 3, 1 / 2] := rfl

/-- Witness: full support and not uniform. -/
theorem skewLaw_nondegenerate : (∀ i, 0 < skewLaw.pmf i) ∧ skewLaw.pmf 0 ≠ skewLaw.pmf 2 := by
  rw [skewLaw_pmf]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-! ### Point masses -/

/-- The library's `FinDist.pure` meets the source description of a unit mass. -/
theorem pure_meets_source : PointSpec (fun i ↦ FinDist.pure i) where
  at_self i := pure_pmf_self i
  off_self _ _ h := pure_pmf_of_ne (Ne.symm h)

/-- The unit-mass test catches an off-by-one index. -/
theorem shiftedPoint_caught : ¬ PointSpec (fun i ↦ FinDist.pure (i + 1)) := fun h ↦ by
  have h0 : (FinDist.pure ((0 : S) + 1)).pmf 0 = 1 := h.at_self 0
  rw [pure_pmf_of_ne (a := (0 : S) + 1) (b := 0) (by decide)] at h0
  exact zero_ne_one h0

/-- Witness: unit masses at distinct states differ. -/
theorem pure_nondegenerate : FinDist.pure (0 : S) ≠ FinDist.pure 2 := fun h ↦ by
  have h0 := congrArg (fun d : FinDist S ↦ d.pmf 0) h
  beta_reduce at h0
  rw [pure_pmf_self, pure_pmf_of_ne (a := (2 : S)) (b := 0) (by decide)] at h0
  exact one_ne_zero h0

/-! ### Expectation -/

/-- The library's `FinDist.expect` meets the source description of expectation. -/
theorem expect_meets_source : ExpectSpec (fun μ f ↦ μ.expect f) where
  const μ c := μ.expect_const c
  indicator μ j := by
    beta_reduce
    rw [expect_eq_sum]
    simp
  add μ f g := μ.expect_add f g
  smul μ c f := (μ.expect_smul c f).trans (smul_eq_mul _ _)
  mono μ f g h := μ.expect_mono f g h
  value μ h0 h1 h2 := by
    beta_reduce
    rw [expect_eq_sum, Fin.sum_univ_three, h0, h1, h2]
    norm_num

/-- The indicator test catches the unweighted average, which still returns
constants and is linear and monotone. -/
theorem uniformAverage_caught : ¬ ExpectSpec (fun _ f ↦ (∑ i, f i) / 3) := fun h ↦ by
  have h1 : (∑ i : S, (if i = 0 then (1 : ℝ) else 0)) / 3 = (FinDist.pure (0 : S)).pmf 0 :=
    h.indicator (FinDist.pure 0) 0
  rw [pure_pmf_self] at h1
  norm_num at h1

/-- Witness: the skewed law against a nonconstant payoff. The planted average gives
`6` and an unweighted sum gives `18`. -/
theorem expect_witness : skewLaw.expect ![0, 6, 12] = 8 := by
  apply expect_meets_source.value skewLaw <;> rw [skewLaw_pmf] <;> norm_num

/-! ### The one-step law -/

/-- The library's `FinDist.finMixture` meets the source description of `λP`. -/
theorem finMixture_meets_source : StepSpec (fun μ P ↦ finMixture μ P) where
  formula μ P j := finMixture_pmf μ P j
  from_point μ P i h := by
    beta_reduce
    rw [eq_pure_of_pmf_eq_one h, finMixture_pure_left]

/-- Planted: the law never moves. -/
theorem frozenStep_caught : ¬ StepSpec (fun μ (_ : S → FinDist S) ↦ μ) := fun h ↦ by
  have e : FinDist.pure (0 : S) = FinDist.pure 1 :=
    h.from_point (FinDist.pure 0) (fun _ ↦ FinDist.pure 1) 0 (pure_pmf_self 0)
  have h0 := congrArg (fun d : FinDist S ↦ d.pmf 0) e
  beta_reduce at h0
  rw [pure_pmf_self, pure_pmf_of_ne (a := (1 : S)) (b := 0) (by decide)] at h0
  exact one_ne_zero h0

/-- One half, as a mixing weight. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Planted: the lazy step `(μ + μP) / 2`. -/
noncomputable def lazyStep {α : Type*} [Fintype α] (μ : FinDist α) (P : α → FinDist α) :
    FinDist α :=
  FinDist.mixture half μ (finMixture μ P)

/-- The lazy step has exactly the invariant laws of the true step. -/
theorem lazyStep_eq_self_iff {α : Type*} [Fintype α] (μ : FinDist α) (P : α → FinDist α) :
    lazyStep μ P = μ ↔ finMixture μ P = μ := by
  have hh : (half : ℝ) = 1 / 2 := rfl
  constructor
  · intro h
    ext j
    have hj := congrArg (fun d : FinDist α ↦ d.pmf j) h
    simp only [lazyStep, mixture_pmf, hh] at hj
    linarith
  · intro h
    ext j
    simp only [lazyStep, mixture_pmf, h]
    ring

/-- So the Poisson criterion's right side cannot tell the lazy step from the true one:
the theorem's meaning depends on `finMixture` only through its invariant laws. -/
theorem poisson_criterion_sees_only_invariant_laws {α : Type*} [Fintype α]
    (P : α → FinDist α) (r : α → ℝ) (g : ℝ) :
    (∀ μ : FinDist α, lazyStep μ P = μ → μ.expect r = g) ↔
      ∀ μ : FinDist α, finMixture μ P = μ → μ.expect r = g :=
  forall_congr' fun μ ↦ imp_congr_left (lazyStep_eq_self_iff μ P)

/-- The start-from-a-point test catches the lazy step. -/
theorem lazyStep_caught : ¬ StepSpec (fun μ P ↦ lazyStep μ P) := fun h ↦ by
  have e : lazyStep (FinDist.pure (0 : S)) (fun _ ↦ FinDist.pure 1) = FinDist.pure 1 :=
    h.from_point (FinDist.pure 0) (fun _ ↦ FinDist.pure 1) 0 (pure_pmf_self 0)
  have h1 := congrArg (fun d : FinDist S ↦ d.pmf 1) e
  have hh : (half : ℝ) = 1 / 2 := rfl
  simp only [lazyStep, mixture_pmf, finMixture_const, pure_pmf_self,
    pure_pmf_of_ne (a := (0 : S)) (b := 1) (by decide), hh] at h1
  norm_num at h1

/-- The three-cycle `0 → 1 → 2 → 0`. -/
noncomputable def cycleChain : S → FinDist S := fun i ↦ FinDist.pure (i + 1)

/-- Witness: one step of the cycle rotates the skewed law, so the result is neither
the initial law nor any row. -/
theorem step_witness : (finMixture skewLaw cycleChain).pmf = ![1 / 2, 1 / 6, 1 / 3] := by
  funext j
  rw [finMixture_pmf, Fin.sum_univ_three, skewLaw_pmf]
  simp only [cycleChain, pure_pmf]
  fin_cases j <;> simp <;> norm_num

/-! ### Invariant laws (inline in #206 as `finMixture μ P = μ`) -/

/-- The inline condition `finMixture μ P = μ` meets the source description of an
invariant law. -/
theorem invariant_meets_source : InvariantSpec (fun P μ ↦ finMixture μ P = μ) where
  formula P μ := by
    beta_reduce
    constructor
    · intro h j
      rw [← finMixture_pmf μ P j, h]
    · intro h
      ext j
      rw [finMixture_pmf, h]
  identity P hP μ := by
    beta_reduce
    have hP' : P = FinDist.pure := funext fun i ↦ eq_pure_of_pmf_eq_one (hP i)
    rw [hP', finMixture_pure_right]
  cycle_uniform P hP μ hμ := by
    beta_reduce
    have hP' : P = fun i ↦ FinDist.pure (i + 1) := funext fun i ↦ eq_pure_of_pmf_eq_one (hP i)
    subst hP'
    ext j
    rw [finMixture_pmf, Fin.sum_univ_three]
    simp only [hμ, pure_pmf]
    fin_cases j <;> simp <;> norm_num
  cycle_point P hP μ hμ hinv := by
    beta_reduce at hinv
    have hP1 : (P 0).pmf 1 = 1 := by simpa using hP 0
    rw [eq_pure_of_pmf_eq_one hμ, finMixture_pure_left] at hinv
    have h1 := congrArg (fun d : FinDist S ↦ d.pmf 1) hinv
    beta_reduce at h1
    rw [hP1, pure_pmf_of_ne (a := (0 : S)) (b := 1) (by decide)] at h1
    exact one_ne_zero h1
  absorb P hP μ := by
    beta_reduce
    have hP' : P = fun _ ↦ FinDist.pure 2 := funext fun i ↦ eq_pure_of_pmf_eq_one (hP i)
    rw [hP', finMixture_const]
    constructor
    · intro h
      rw [← h]
      exact pure_pmf_self 2
    · intro h
      exact (eq_pure_of_pmf_eq_one h).symm

/-- Planted: the harmonic condition `Pμ = μ` (columns instead of rows). -/
theorem harmonic_caught :
    ¬ InvariantSpec (fun P μ ↦ ∀ j, ∑ i, (P j).pmf i * μ.pmf i = μ.pmf j) := fun h ↦ by
  have h2 := (h.absorb (fun _ ↦ FinDist.pure 2) (fun _ ↦ pure_pmf_self 2)
    (FinDist.pure 2)).mpr (pure_pmf_self 2) 0
  simp [Fin.sum_univ_three] at h2

/-- Training state `0` moves to job `1`; jobs `1` and `2` are absorbing. -/
noncomputable def trainingChain : S → FinDist S :=
  fun i ↦ if i = 2 then FinDist.pure 2 else FinDist.pure 1

theorem trainingChain_zero : (trainingChain 0).pmf 1 = 1 := by simp [trainingChain]

theorem trainingChain_one : (trainingChain 1).pmf 1 = 1 := by simp [trainingChain]

theorem trainingChain_two : (trainingChain 2).pmf 2 = 1 := by simp [trainingChain]

/-- Witness: the uniform law is a full-support invariant law of the periodic cycle,
and the training chain has two distinct invariant laws. -/
theorem invariant_witness :
    finMixture FinDist.uniform cycleChain = FinDist.uniform ∧
      finMixture (FinDist.pure 1) trainingChain = FinDist.pure 1 ∧
      finMixture (FinDist.pure 2) trainingChain = FinDist.pure 2 := by
  refine ⟨invariant_meets_source.cycle_uniform cycleChain (fun i ↦ pure_pmf_self (i + 1))
    FinDist.uniform (fun i ↦ by rw [uniform_pmf]; norm_num), ?_, ?_⟩ <;>
    (rw [finMixture_pure_left]; simp [trainingChain])

/-! ### The Poisson equation (inline in #206) -/

/-- The inline equation `r i + ((P i).expect v - v i) = g` meets the source
description of the average-reward evaluation equation. -/
theorem poissonEq_meets_source :
    EvalSpec (fun P r g v ↦ ∀ i, r i + ((P i).expect v - v i) = g) where
  formula P r g h := by
    beta_reduce
    refine forall_congr' fun s ↦ ?_
    rw [expect_eq_sum]
    simp only [smul_eq_mul]
    constructor <;> intro e <;> linarith
  constant P c i := by
    beta_reduce
    rw [expect_const]
    ring
  transient P h0 h1 h2 := by
    beta_reduce
    intro i
    fin_cases i <;>
      simp [expect_of_pmf_eq_one h0, expect_of_pmf_eq_one h1, expect_of_pmf_eq_one h2] <;>
      norm_num
  wrong_gain P _ _ h2 v hv := by
    beta_reduce at hv
    have e := hv 2
    rw [expect_of_pmf_eq_one h2] at e
    norm_num at e

/-- Planted: the transposed kernel (`∑ⱼ p(s | j) h(j)` in place of `∑ⱼ p(j | s) h(j)`). -/
theorem transposedPoisson_caught :
    ¬ EvalSpec (fun P r g v ↦ ∀ i, r i + ((∑ j, (P j).pmf i * v j) - v i) = g) := fun h ↦ by
  have e := h.transient trainingChain trainingChain_zero trainingChain_one trainingChain_two 1
  norm_num [trainingChain, Fin.sum_univ_three] at e

/-- Witness, end to end through #206's theorem: in the training chain the reward
`(5, 2, 2)` has gain `2` with the nonconstant bias `(3, 0, 0)`; the reward `(0, 2, 3)`
matches gain `2` on the invariant law at job `1` yet has no solution, because the
other invariant law disagrees. -/
theorem poisson_witness :
    (∃ v : S → ℝ, ∀ i, ![5, 2, 2] i + ((trainingChain i).expect v - v i) = 2) ∧
      (FinDist.pure (1 : S)).expect ![0, 2, 3] = 2 ∧
      ¬ ∃ v : S → ℝ, ∀ i, ![0, 2, 3] i + ((trainingChain i).expect v - v i) = 2 := by
  refine ⟨⟨![3, 0, 0], poissonEq_meets_source.transient trainingChain trainingChain_zero
    trainingChain_one trainingChain_two⟩, by simp [expect_pure], fun hv ↦ ?_⟩
  have e := (exists_poisson_iff trainingChain ![0, 2, 3] 2).mp hv (FinDist.pure 2)
    invariant_witness.2.2
  rw [expect_pure] at e
  norm_num at e

/-! ### Ledger summary -/

/-- Every definition beneath #206 meets its frozen source tests. -/
theorem poisson_definitions_meet_sources :
    DistSpec (FinDist S) (fun μ ↦ μ.pmf) ∧ PointSpec (fun i ↦ FinDist.pure i) ∧
      ExpectSpec (fun μ f ↦ μ.expect f) ∧ StepSpec (fun μ P ↦ finMixture μ P) ∧
      InvariantSpec (fun P μ ↦ finMixture μ P = μ) ∧
      EvalSpec (fun P r g v ↦ ∀ i, r i + ((P i).expect v - v i) = g) :=
  ⟨findist_meets_source, pure_meets_source, expect_meets_source, finMixture_meets_source,
    invariant_meets_source, poissonEq_meets_source⟩

/-- Every planted wrong definition fails its frozen source tests. -/
theorem planted_definitions_caught :
    ¬ DistSpec SubProbability (fun μ ↦ μ.val) ∧ ¬ DistSpec OpenSimplex (fun μ ↦ μ.val) ∧
      ¬ PointSpec (fun i ↦ FinDist.pure (i + 1)) ∧
      ¬ ExpectSpec (fun _ f ↦ (∑ i, f i) / 3) ∧
      ¬ StepSpec (fun μ (_ : S → FinDist S) ↦ μ) ∧ ¬ StepSpec (fun μ P ↦ lazyStep μ P) ∧
      ¬ InvariantSpec (fun P μ ↦ ∀ j, ∑ i, (P j).pmf i * μ.pmf i = μ.pmf j) ∧
      ¬ EvalSpec (fun P r g v ↦ ∀ i, r i + ((∑ j, (P j).pmf i * v j) - v i) = g) :=
  ⟨subProbability_caught, openSimplex_caught, shiftedPoint_caught, uniformAverage_caught,
    frozenStep_caught, lazyStep_caught, harmonic_caught, transposedPoisson_caught⟩

end MathEconLib.Probability.FinDist.Fidelity
