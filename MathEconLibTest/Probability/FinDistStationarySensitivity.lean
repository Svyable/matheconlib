/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StationarySensitivity

/-!
# A retention shock attains the stationary earnings bound

Job finding stays at 40% while retention falls from 90% to 80%. Employment
falls from 4/5 to 2/3. At 150 per employed period the mean loss is exactly 20.
Weighting the changed row at the baseline employment share would give 24.
-/

open MathEconLib.Probability FinDist

namespace MathEconLibTest.Retention

/-- Employment law at share `p`. -/
public noncomputable def law (p : Set.Icc (0 : ℝ) 1) : FinDist Bool :=
  mixture p (FinDist.pure true) (FinDist.pure false)

/-- Transition rows at retention rate `p`. -/
public noncomputable def rows (p : Set.Icc (0 : ℝ) 1) (s : Bool) : FinDist Bool :=
  if s then law p else law ⟨2 / 5, by norm_num⟩

private lemma coefficient :
    dobrushin (rows ⟨9 / 10, by norm_num⟩) = 1 / 2 := by
  let P := rows ⟨9 / 10, by norm_num⟩
  have h := isLeast_finMixture_lipschitz_rowDiameter P
  apply le_antisymm
  · apply h.2
    refine ⟨by norm_num, (sum_abs_finMixture_sub_le_iff_row_pair_bound P
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ?_⟩
    intro i j
    cases i <;> cases j <;>
      norm_num [P, rows, law, Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe]
  · have hp := (sum_abs_finMixture_sub_le_iff_row_pair_bound P h.1.1).mp h.1.2 true false
    change 1 / 2 ≤ dobrushin P
    norm_num [P, rows, law, Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe] at hp ⊢
    linarith only [hp]

/-- Both the certified upper bound and the realized absolute loss equal 20. -/
public theorem retention_loss :
    let P := rows ⟨9 / 10, by norm_num⟩
    let Q := rows ⟨4 / 5, by norm_num⟩
    let μ := law ⟨4 / 5, by norm_num⟩
    let ν := law ⟨2 / 3, by norm_num⟩
    let w : Bool → ℝ := fun i ↦ if i then 150 else 0
    let bound := ν.expect (fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) /
      (1 - dobrushin P) * Metric.diam (Set.range w)
    |ν.expect w - μ.expect w| ≤ bound ∧ bound = 20 ∧ μ.expect w - ν.expect w = 20 := by
  intro P Q μ ν w bound
  have hμ : finMixture μ P = μ := by
    apply FinDist.ext
    intro i
    cases i <;>
      norm_num [finMixture_pmf, μ, P, rows, law, Fintype.sum_bool,
        mixture_pmf, pure_pmf, -pmf_eq_coe]
  have hν : finMixture ν Q = ν := by
    apply FinDist.ext
    intro i
    cases i <;>
      norm_num [finMixture_pmf, ν, Q, rows, law, Fintype.sum_bool,
        mixture_pmf, pure_pmf, -pmf_eq_coe]
  have hc : dobrushin P = 1 / 2 := coefficient
  refine ⟨stationary_expect_sub_le_weighted hμ hν (by rw [hc]; norm_num) w, ?_, ?_⟩
  · have hr : Set.range w = ({0, 150} : Set ℝ) := by
      ext x
      simp [w]
    unfold bound
    rw [hc, hr, Metric.diam_pair, Real.dist_eq]
    norm_num [expect_eq_sum, ν, P, Q, rows, law, Fintype.sum_bool,
      mixture_pmf, pure_pmf, -pmf_eq_coe]
  · norm_num [expect_eq_sum, w, μ, ν, law, Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe]

-- Under the alternative each state is absorbing. Every candidate law qualifies.
example {P : Bool → FinDist Bool} {μ : FinDist Bool} (hμ : finMixture μ P = μ)
    (hq : dobrushin P < 1) (ν : FinDist Bool) :
    (∑ i, |μ.pmf i - ν.pmf i|) / 2 ≤
      ν.expect (fun i ↦ (∑ j, |(P i).pmf j - (FinDist.pure i).pmf j|) / 2) /
        (1 - dobrushin P) :=
  stationary_dist_le_weighted hμ (finMixture_pure_right ν) hq

/-- With job finding fixed at one half, raising retention from one half to one
-- makes everyone employed at stationarity. The old weights predict at most 1/4.
The corrected distance and forecast error bounds are both attained. -/
public theorem retention_baseline_sharp :
    let μ := law ⟨1 / 2, by norm_num⟩
    let ν := FinDist.pure true
    let P := fun _ : Bool ↦ μ
    let Q := fun i : Bool ↦ if i then ν else μ
    let e := fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2
    let w := fun i : Bool ↦ if i then (1 : ℝ) else 0
    let gain := fun i ↦ w i - w i + ((Q i).expect w - (P i).expect w)
    let bound := μ.expect e / (1 - dobrushin P - Metric.diam (Set.range e))
    finMixture μ P = μ ∧ finMixture ν Q = ν ∧ dobrushin P = 0 ∧
      μ.expect (fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) / (1 - dobrushin P) <
        (∑ i, |μ.pmf i - ν.pmf i|) / 2 ∧
      (∀ i, w i + ((P i).expect w - w i) = μ.expect w) ∧
      Metric.diam (Set.range e) < 1 - dobrushin P ∧
      (∑ i, |μ.pmf i - ν.pmf i|) / 2 = bound ∧ bound = 1 / 2 ∧
      |ν.expect w - μ.expect w - μ.expect gain| = bound * Metric.diam (Set.range gain) ∧
      bound * Metric.diam (Set.range gain) = 1 / 4 := by
  intro μ ν P Q e w gain bound
  have hc : dobrushin P = 0 := by
    have h := isLeast_finMixture_lipschitz_rowDiameter P
    apply le_antisymm _ h.1.1
    apply h.2
    refine ⟨le_rfl, fun a b ↦ ?_⟩
    simp [P, finMixture_const]
  refine ⟨finMixture_const μ μ, ?_, hc, ?_⟩
  · change finMixture (FinDist.pure true) Q = ν
    rw [finMixture_pure_left]
    rfl
  · have he : Set.range e = ({0, 1 / 2} : Set ℝ) := by
      ext x
      norm_num [Set.mem_range, Bool.exists_bool, e, μ, ν, P, Q, law, Fintype.sum_bool,
        mixture_pmf, pure_pmf, -pmf_eq_coe, eq_comm]
    have hg : gain = e := by
      funext i
      cases i <;> norm_num [gain, w, e, expect_eq_sum, μ, ν, P, Q, law, Fintype.sum_bool,
        mixture_pmf, pure_pmf, -pmf_eq_coe]
    unfold bound
    rw [hc, hg, he, Metric.diam_pair, Real.dist_eq]
    norm_num [expect_eq_sum, w, e, μ, ν, P, Q, law, Fintype.sum_bool, mixture_pmf,
      pure_pmf, -pmf_eq_coe]

/-- At wage 30 the baseline pays 15 in expectation. Job finding may move by a
quarter in either direction, while retention stays at one half. A recurring
transfer guarantees a strict improvement for all stationary outcomes exactly
when it exceeds five. The adverse endpoint has employment one third. -/
public theorem robust_transfer_iff (b : ℝ) :
    let μ := law ⟨1 / 2, by norm_num⟩
    let ε := fun i : Bool ↦ if i then (0 : ℝ) else 1 / 4
    let w := fun i : Bool ↦ if i then (30 : ℝ) else 0
    (∀ (Q : Bool → FinDist Bool) (ν : FinDist Bool), finMixture ν Q = ν →
      (∀ i, (∑ j, |μ.pmf j - (Q i).pmf j|) / 2 ≤ ε i) →
      μ.expect w < ν.expect (fun i ↦ w i + b)) ↔ 5 < b := by
  intro μ ε w
  constructor
  · intro h
    let Q := fun i : Bool ↦ if i then μ else law ⟨1 / 4, by norm_num⟩
    let ν := law ⟨1 / 3, by norm_num⟩
    have hν : finMixture ν Q = ν := by
      apply FinDist.ext
      intro i
      cases i <;> norm_num [ν, Q, μ, law, finMixture_pmf, Fintype.sum_bool,
        mixture_pmf, pure_pmf, -pmf_eq_coe]
    have hbad := h Q ν hν (by
      intro i
      cases i <;> norm_num [Q, μ, ε, law, Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe])
    norm_num [expect_eq_sum, μ, ν, w, law, Fintype.sum_bool, mixture_pmf,
      pure_pmf, -pmf_eq_coe] at hbad
    linarith
  · intro hb Q ν hν herr
    let P := fun _ : Bool ↦ μ
    let score := fun i : Bool ↦ (if i then (15 : ℝ) else 5) + b
    have hc : dobrushin P = 0 := by
      have h := isLeast_finMixture_lipschitz_rowDiameter P
      apply le_antisymm _ h.1.1
      apply h.2
      refine ⟨le_rfl, fun a c ↦ ?_⟩
      simp [P, finMixture_const]
    have hw : Set.range w = ({0, 30} : Set ℝ) := by
      ext x
      simp [w]
    refine lt_of_lt_of_le ?_ (stationary_payoff_lower_of_row_error
      (show finMixture μ P = μ from finMixture_const μ μ) hν (by rw [hc]; norm_num)
      P ε (fun i ↦ w i + b) w score (k := 10) (by norm_num) herr ?_ ?_)
    · norm_num [expect_eq_sum, μ, score, w, law, Fintype.sum_bool, mixture_pmf,
        pure_pmf, -pmf_eq_coe]
      linarith
    · intro i j
      rw [hc]
      cases i <;> cases j <;> norm_num [score]
    · intro i
      rw [hw, Metric.diam_pair, Real.dist_eq]
      cases i <;> norm_num [expect_eq_sum, P, μ, ε, score, w, law, Fintype.sum_bool,
        mixture_pmf, pure_pmf, -pmf_eq_coe] <;> linarith

end MathEconLibTest.Retention
