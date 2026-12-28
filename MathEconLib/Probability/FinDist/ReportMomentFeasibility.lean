/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.Ring

/-!
# Report moment feasibility under a common information experiment

A finite prior, prescribed report law, and finitely many conditional moments
must arise from one joint distribution, not separate experiments for each
moment. Moment rows are multiplied by the report mass. A zero-mass report
therefore imposes no fictitious posterior restriction. Toda's finite algebraic
Farkas lemma gives an exact signed-price obstruction to implementation.
-/

@[expose] public noncomputable section

open BigOperators Matrix
open MathEconLib.Optimization.FiniteLP

namespace MathEconLib.Probability.FinDist

variable {S R K : Type*} [Fintype S] [Fintype R]

private theorem equality_feasible_iff {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix J I ℝ) (b : J → ℝ) :
    (∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ A.mulVec x = b) ↔
    (∀ q : J → ℝ, (∀ i, 0 ≤ (A.transpose.mulVec q) i) → 0 ≤ dotProduct b q) := by
  classical
  constructor
  · rintro ⟨x, hx, he⟩ q hq
    rw [← he, ← accounting]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (hx i)
  · intro h
    let a (i : I) : Module.Dual ℝ (J → ℝ) :=
      { toFun := fun q ↦ dotProduct (A.transpose i) q
        map_add' := by
          intro v w
          simp [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c v
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    let f : Module.Dual ℝ (J → ℝ) :=
      { toFun := fun q ↦ dotProduct b q
        map_add' := by
          intro v w
          simp [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c v
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    obtain ⟨x, hx, he⟩ := Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg
      Finset.univ a f (fun q hq ↦ h q (fun i ↦ hq i (Finset.mem_univ i)))
    refine ⟨x, hx, ?_⟩
    funext j
    have hrow := LinearMap.congr_fun he (Pi.single j 1)
    simp [f, a, LinearMap.sum_apply, dotProduct, Pi.single_apply, mul_ite] at hrow
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hrow.symm

variable [DecidableEq S] [DecidableEq R]

/-- Rows for state masses, report masses and weighted conditional moments. -/
def reportMomentMatrix (f : K → S → ℝ) : Matrix (S ⊕ R ⊕ (R × K)) (S × R) ℝ :=
  fun a z ↦ match a with
  | .inl s => if z.1 = s then 1 else 0
  | .inr (.inl r) => if z.2 = r then 1 else 0
  | .inr (.inr (r, k)) => if z.2 = r then f k z.1 else 0

/-- Report moment targets are scaled by the actual prescribed report probability. -/
def reportMomentTarget (d : FinDist S) (r : FinDist R) (m : R → K → ℝ) :
    S ⊕ R ⊕ (R × K) → ℝ :=
  Sum.elim d.pmf (Sum.elim r.pmf fun z ↦ r.pmf z.1 * m z.1 z.2)

/-- Real implementation means one joint law with the two prescribed marginals,
and every target moment satisfied on positive-mass reports. -/
def ImplementsMoments (d : FinDist S) (r : FinDist R) (f : K → S → ℝ)
    (m : R → K → ℝ) (j : FinDist (S × R)) : Prop :=
  j.map Prod.fst = d ∧ j.map Prod.snd = r ∧
    ∀ a, 0 < r.pmf a → ∀ k,
      (j.conditionalOnOrSelf {z | z.2 = a}).expect (fun z ↦ f k z.1) = m a k

omit [DecidableEq S] in
private theorem report_mass (j : FinDist (S × R)) (a : R) :
    j.probEvent {z | z.2 = a} = (j.map Prod.snd).pmf a := by
  rw [FinDist.probEvent_eq_sum_filter]
  simp [FinDist.map_apply]

private theorem row_state (j : FinDist (S × R)) (f : K → S → ℝ) (s : S) :
    ((reportMomentMatrix f).mulVec j.pmf) (.inl s) = (j.map Prod.fst).pmf s := by
  simp [reportMomentMatrix, Matrix.mulVec, dotProduct, FinDist.map_apply, Finset.sum_filter,
    ite_mul]

private theorem row_report (j : FinDist (S × R)) (f : K → S → ℝ) (r : R) :
    ((reportMomentMatrix f).mulVec j.pmf) (.inr (.inl r)) = (j.map Prod.snd).pmf r := by
  simp [reportMomentMatrix, Matrix.mulVec, dotProduct, FinDist.map_apply, Finset.sum_filter,
    ite_mul]

private theorem row_moment (j : FinDist (S × R)) (f : K → S → ℝ) (r : R) (k : K) :
    ((reportMomentMatrix f).mulVec j.pmf) (.inr (.inr (r,k))) =
      (j.map Prod.snd).pmf r * (j.conditionalOnOrSelf {z | z.2 = r}).expect
        (fun z ↦ f k z.1) := by
  rw [← report_mass, ← smul_eq_mul, FinDist.probEvent_smul_expect_conditionalOnOrSelf]
  simp [reportMomentMatrix, Matrix.mulVec, dotProduct, FinDist.expect, smul_eq_mul,
    ite_mul, mul_comm]

/-- Exact conversion between the native joint law and its linear balance system. -/
theorem implements_iff_rows (d : FinDist S) (r : FinDist R) (f : K → S → ℝ)
    (m : R → K → ℝ) (j : FinDist (S × R)) :
    ImplementsMoments d r f m j ↔
      (reportMomentMatrix f).mulVec j.pmf = reportMomentTarget d r m := by
  constructor
  · rintro ⟨hd, hr, hm⟩
    funext a
    rcases a with a | a
    · rw [row_state, hd]
      rfl
    rcases a with a | ⟨a,k⟩
    · rw [row_report, hr]
      rfl
    · rw [row_moment, hr]
      change r.pmf a * _ = r.pmf a * m a k
      rcases eq_or_lt_of_le (r.nonneg a) with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      · rw [hm a hp k]
  · intro h
    have hd : j.map Prod.fst = d := by
      apply FinDist.ext
      intro a
      have ha := congrFun h (.inl a)
      rw [row_state] at ha
      exact ha
    have hr : j.map Prod.snd = r := by
      apply FinDist.ext
      intro a
      have ha := congrFun h (.inr (.inl a))
      rw [row_report] at ha
      exact ha
    refine ⟨hd, hr, fun a hp k ↦ ?_⟩
    have ha := congrFun h (.inr (.inr (a,k)))
    rw [row_moment, hr] at ha
    exact mul_left_cancel₀ hp.ne' ha

/-- A feasible nonnegative table is automatically normalized by its prior rows. -/
theorem exists_implementation_iff_rows (d : FinDist S) (r : FinDist R) (f : K → S → ℝ)
    (m : R → K → ℝ) :
    (∃ j : FinDist (S × R), ImplementsMoments d r f m j) ↔
      ∃ x : S × R → ℝ, (∀ z, 0 ≤ x z) ∧
        (reportMomentMatrix f).mulVec x = reportMomentTarget d r m := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.pmf, j.nonneg, (implements_iff_rows d r f m j).1 hj⟩
  · rintro ⟨x, hx, he⟩
    have hrow (s : S) :
        (∑ z : S × R, (if z.1 = s then (1 : ℝ) else 0) * x z) = d.pmf s :=
      congrFun he (.inl s)
    have hsum : ∑ z, x z = 1 := by
      rw [← d.sum_one]
      simp_rw [← hrow]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp [ite_mul]
    let j : FinDist (S × R) := ⟨x, hx, hsum⟩
    exact ⟨j, (implements_iff_rows d r f m j).2 he⟩

/-- The conditional report kernel, with an arbitrary native fallback at null states. -/
def reportKernel (j : FinDist (S × R)) (s : S) : FinDist R :=
  (j.conditionalOnOrSelf {z | z.1 = s}).map Prod.snd

/-- Implement a common report kernel by sampling the prior then the report. -/
def lawFromReportKernel (d : FinDist S) (k : S → FinDist R) : FinDist (S × R) :=
  FinDist.finMixture d (fun s ↦ (k s).map (fun r ↦ (s,r)))

/-- The weighted conditional report law reproduces the joint mass at each state and report. -/
theorem reportKernel_weighted (j : FinDist (S × R)) (s : S) (r : R) :
    (j.map Prod.fst).pmf s * (reportKernel j s).pmf r = j.pmf (s,r) := by
  have h : (j.map Prod.fst).pmf s = j.probEvent {z | z.1 = s} := by
    simp [FinDist.map_apply, FinDist.probEvent_eq_sum_filter]
  rw [h, reportKernel, FinDist.pmf_eq_coe, FinDist.map_apply, Finset.mul_sum]
  simp_rw [FinDist.probEvent_mul_conditionalOnOrSelf_apply]
  simp [Finset.sum_filter, Fintype.sum_prod_type]

/-- Every joint law is realized by a single conditional information kernel,
including states with prior mass zero. -/
theorem lawFromReportKernel_eq (j : FinDist (S × R)) :
    lawFromReportKernel (j.map Prod.fst) (reportKernel j) = j := by
  apply FinDist.ext
  intro z
  rcases z with ⟨s,r⟩
  rw [lawFromReportKernel, FinDist.finMixture_pmf]
  have hk (t : S) :
      ((reportKernel j t).map (fun a ↦ (t,a))).pmf (s,r) =
        if t = s then (reportKernel j t).pmf r else 0 := by
    rw [FinDist.pmf_eq_coe, FinDist.map_apply]
    by_cases ht : t = s
    · subst ht
      simp [Finset.sum_filter]
    · simp [ht]
  simp_rw [hk, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s), reportKernel_weighted]

/-- The joint implementation criterion is a common report-kernel criterion, not
a different choice of kernel for each conditional target. -/
theorem exists_implementation_iff_kernel (d : FinDist S) (r : FinDist R)
    (f : K → S → ℝ) (m : R → K → ℝ) :
    (∃ j : FinDist (S × R), ImplementsMoments d r f m j) ↔
    ∃ k : S → FinDist R, ImplementsMoments d r f m (lawFromReportKernel d k) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨reportKernel j, ?_⟩
    rw [← hj.1, lawFromReportKernel_eq]
    rw [hj.1]
    exact hj
  · rintro ⟨k, hk⟩
    exact ⟨_, hk⟩

variable [Fintype K]

/-- Exact signed-price criterion: all proposed state/report/moment rows are
jointly implementable iff every row valuation nonnegative on all possible
state-report pairs values the target vector nonnegatively. -/
theorem exists_implementation_iff_prices (d : FinDist S) (r : FinDist R)
    (f : K → S → ℝ) (m : R → K → ℝ) :
    (∃ j : FinDist (S × R), ImplementsMoments d r f m j) ↔
    ∀ q : S ⊕ R ⊕ (R × K) → ℝ,
      (∀ z, 0 ≤ ((reportMomentMatrix f).transpose.mulVec q) z) →
      0 ≤ dotProduct (reportMomentTarget d r m) q := by
  rw [exists_implementation_iff_rows, equality_feasible_iff]

/-- When implementation fails there is an actual strict signed-price obstruction. -/
theorem not_implements_iff_obstruction (d : FinDist S) (r : FinDist R)
    (f : K → S → ℝ) (m : R → K → ℝ) :
    (¬ ∃ j : FinDist (S × R), ImplementsMoments d r f m j) ↔
    ∃ q : S ⊕ R ⊕ (R × K) → ℝ,
      (∀ z, 0 ≤ ((reportMomentMatrix f).transpose.mulVec q) z) ∧
      dotProduct (reportMomentTarget d r m) q < 0 := by
  rw [exists_implementation_iff_prices]
  push Not
  rfl

end MathEconLib.Probability.FinDist

