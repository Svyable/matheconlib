/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StationaryCertificate

/-!
# A break-even retention fee from two imperfect trial potentials

Initially half the population earns 120 and half earns zero. Job finding stays
at one half while retention rises to three quarters. The old population and
two trial values give intervals [70, 80] and [80, 90]. Their intersection
identifies the new mean without using the new employment share.
-/

open MathEconLib.Probability FinDist

@[expose] public noncomputable section

namespace MathEconLibTest.RetentionFee

/-- A population with employment share p. -/
def population (p : Set.Icc (0 : ℝ) 1) : FinDist Bool :=
  mixture p (FinDist.pure true) (FinDist.pure false)

/-- The trial population before the reform. -/
def oldLaw := population ⟨1 / 2, by norm_num⟩

/-- The proposed transition rows. -/
def reform (i : Bool) := if i then population ⟨3 / 4, by norm_num⟩ else oldLaw

/-- Pay x only in employment. -/
def employed (x : ℝ) (i : Bool) : ℝ := if i then x else 0

private lemma coefficient : dobrushin reform = 1 / 4 := by
  have h := isLeast_finMixture_lipschitz_rowDiameter reform
  apply le_antisymm
  · apply h.2
    refine ⟨by norm_num, (sum_abs_finMixture_sub_le_iff_row_pair_bound reform
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr ?_⟩
    intro i j
    cases i <;> cases j <;>
      norm_num [reform, oldLaw, population, Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe]
  · have hp := (sum_abs_finMixture_sub_le_iff_row_pair_bound reform h.1.1).mp h.1.2 true false
    norm_num [reform, oldLaw, population, Fintype.sum_bool, mixture_pmf,
      pure_pmf, -pmf_eq_coe] at hp
    linarith only [hp]

private lemma trial (μ : FinDist Bool) (hμ : finMixture μ reform = μ) (x : ℝ) :
    |μ.expect (employed 120) - (60 + x / 8)| ≤ 1 / 6 * |120 - 3 * x / 4| := by
  let f := driftReward reform (employed 120) (employed x)
  have h₀ : f false = x / 2 := by
    norm_num [f, driftReward, reform, oldLaw, population, employed, expect_eq_sum,
      Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe]
    ring
  have h₁ : f true = 120 - x / 4 := by
    norm_num [f, driftReward, reform, population, employed, expect_eq_sum,
      Fintype.sum_bool, mixture_pmf, pure_pmf, -pmf_eq_coe]
    ring
  have he : oldLaw.expect f = 60 + x / 8 := by
    norm_num [expect_eq_sum, Fintype.sum_bool, h₀, h₁, oldLaw, population,
      mixture_pmf, pure_pmf, -pmf_eq_coe]
    ring
  have hr : Set.range f = ({f true, f false} : Set ℝ) := by
    ext y
    simp [or_comm]
  have hd : Metric.diam (Set.range f) = |120 - 3 * x / 4| := by
    rw [hr, Metric.diam_pair, Real.dist_eq, h₀, h₁]
    congr 1
    ring
  have h := stationary_reward_error_le hμ (by rw [coefficient]; norm_num)
    oldLaw (employed 120) (employed x)
  unfold stationaryRewardRadius at h
  rw [he, hd, coefficient] at h
  norm_num [finMixture_pmf, Fintype.sum_bool, reform, oldLaw, population,
    mixture_pmf, pure_pmf, -pmf_eq_coe] at h ⊢
  exact h

/-- A uniform per-period fee leaves a strict gain exactly below 20. -/
theorem fee_cutoff (μ : FinDist Bool) (hμ : finMixture μ reform = μ) (fee : ℝ) :
    oldLaw.expect (employed 120) < μ.expect (employed 120) - fee ↔ fee < 20 := by
  have lo := (abs_le.mp (trial μ hμ 200)).1
  have hi := (abs_le.mp (trial μ hμ 120)).2
  have hb : oldLaw.expect (employed 120) = 60 := by
    norm_num [expect_eq_sum, employed, Fintype.sum_bool, oldLaw, population,
      mixture_pmf, pure_pmf, -pmf_eq_coe]
  norm_num at lo hi
  rw [hb]
  constructor <;> intro h <;> linarith only [h, lo, hi]

-- Check separately that a stationary population exists for this example.
example : ∃ μ, finMixture μ reform = μ := by
  refine ⟨population ⟨2 / 3, by norm_num⟩, ?_⟩
  apply FinDist.ext
  intro i
  cases i <;> norm_num [finMixture_pmf, Fintype.sum_bool, reform, oldLaw,
    population, mixture_pmf, pure_pmf, -pmf_eq_coe]

end MathEconLibTest.RetentionFee
