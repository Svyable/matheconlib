/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.MixtureStability
public import MathEconLib.Probability.FinDist.Poisson

/-!
# Stationary sensitivity under a change of transition rows

Only the baseline rows need to contract. A candidate law can first be tested by
its one-step residual. For a stationary law of a new policy, the residual is at
most the average row change under that new law. Distances use half the ℓ¹ sum.

## Main statements

* `FinDist.stationary_dist_le_residual`: A certificate for any proposed law.
* `FinDist.stationary_dist_le_weighted`: A bound priced at the new stationary law.
* `FinDist.exists_poisson_diam_le`: Existence and spread of the baseline potential.
* `FinDist.exists_stationary_reward_response`: One potential prices every policy change.
* `FinDist.stationary_expect_sub_le_weighted`: Sensitivity of long-run mean rewards.
* `FinDist.stationary_dist_le_baseline`: Price row changes using baseline frequencies.
* `FinDist.stationary_forecast_error_le`: Bound the error of a baseline payoff forecast.
* `FinDist.stationary_score_le`: Transfer a score between stationary laws.
* `FinDist.stationary_payoff_lower_of_row_error`: Certify payoffs under uncertain transitions.
-/

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

-- Local copy of the weighted mixture estimate from the fork's MixtureStability
-- (53756a6e), pending the shared overlap API.
private theorem weighted_rows (μ : FinDist β) (P Q : β → FinDist α) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture μ Q).pmf a|) ≤
      ∑ b, μ.pmf b * (∑ a, |(P b).pmf a - (Q b).pmf a|) := by
  calc
    (∑ a, |(finMixture μ P).pmf a - (finMixture μ Q).pmf a|) =
        ∑ a, |∑ b, μ.pmf b * ((P b).pmf a - (Q b).pmf a)| := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [finMixture_pmf, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, |μ.pmf b * ((P b).pmf a - (Q b).pmf a)| := by
      exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, μ.pmf b * (∑ a, |(P b).pmf a - (Q b).pmf a|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp only [abs_mul, abs_of_nonneg (μ.nonneg b), Finset.mul_sum]

public section

variable [Nonempty α] {P Q : α → FinDist α} {μ ν : FinDist α}

/-- A proposed law need not itself be stationary. Its one-step discrepancy
under the baseline bounds its distance to the baseline stationary law. -/
theorem stationary_dist_le_residual (hμ : finMixture μ P = μ) (hq : dobrushin P < 1)
    (ν : FinDist α) :
    (∑ i, |μ.pmf i - ν.pmf i|) / 2 ≤
      ((∑ i, |(finMixture ν P).pmf i - ν.pmf i|) / 2) / (1 - dobrushin P) := by
  have hc := (isLeast_finMixture_lipschitz_rowDiameter P).1.2 μ ν
  rw [hμ] at hc
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    abs_sub_le (μ.pmf i) ((finMixture ν P).pmf i) (ν.pmf i)
  rw [Finset.sum_add_distrib] at ht
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  linarith only [ht, hc]

/-- A change in a row is weighted by how often the new policy visits that state.
There is no contraction assumption on the new policy. -/
theorem stationary_dist_le_weighted (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν)
    (hq : dobrushin P < 1) :
    (∑ i, |μ.pmf i - ν.pmf i|) / 2 ≤
      ν.expect (fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) / (1 - dobrushin P) := by
  apply (stationary_dist_le_residual hμ hq ν).trans
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hq).le
  have hw := weighted_rows ν P Q
  rw [hν] at hw
  simpa only [expect_eq_sum, smul_eq_mul, ← mul_div_assoc, div_eq_mul_inv,
    mul_assoc, Finset.sum_mul] using div_le_div_of_nonneg_right hw (by norm_num : (0 : ℝ) ≤ 2)

/-- A contracting baseline supplies a potential with controlled spread for every reward. -/
theorem exists_poisson_diam_le (hμ : finMixture μ P = μ) (hq : dobrushin P < 1)
    (r : α → ℝ) :
    ∃ v : α → ℝ, (∀ i, r i + ((P i).expect v - v i) = μ.expect r) ∧
      Metric.diam (Set.range v) ≤ Metric.diam (Set.range r) / (1 - dobrushin P) := by
  have hu (a b : FinDist α) (ha : finMixture a P = a) (hb : finMixture b P = b) : a = b := by
    have hs := stationary_dist_le_residual ha hq b
    rw [hb] at hs
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_div] at hs
    have hz : ∑ i, |a.pmf i - b.pmf i| = 0 :=
      le_antisymm (by linarith only [hs]) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    apply FinDist.ext
    intro i
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hz i (Finset.mem_univ i)))
  obtain ⟨v, hv⟩ := exists_poisson_of_unique_stationary hμ hu r
  refine ⟨v, hv, (le_div_iff₀ (sub_pos.mpr hq)).mpr ?_⟩
  have hd : Metric.diam (Set.range v) ≤ Metric.diam (Set.range r) +
      Metric.diam (Set.range fun i ↦ (P i).expect v) := by
    apply Metric.diam_le_of_forall_dist_le_of_nonempty (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have bound (f : α → ℝ) : |f i - f j| ≤ Metric.diam (Set.range f) := by
      rw [← Real.dist_eq]
      exact Metric.dist_le_diam_of_mem (Set.finite_range f).isBounded
        (Set.mem_range_self i) (Set.mem_range_self j)
    rw [Real.dist_eq, show v i - v j = r i - r j + ((P i).expect v - (P j).expect v) by
      linarith only [hv i, hv j]]
    exact (abs_add_le _ _).trans (add_le_add (bound r) (bound fun i ↦ (P i).expect v))
  linarith only [hd, diam_range_expect_le_dobrushin_mul_diam P v]

/-- The stationary reward change is a weighted average of one-step changes.
The same potential works for every alternative, so the baseline is solved once. -/
theorem exists_stationary_reward_response (hμ : finMixture μ P = μ) (hq : dobrushin P < 1)
    (r : α → ℝ) :
    ∃ v : α → ℝ, ∀ (Q : α → FinDist α) (ν : FinDist α), finMixture ν Q = ν →
      (ν.expect r - μ.expect r = ν.expect (fun i ↦ (Q i).expect v - (P i).expect v)) ∧
      ∀ i, |(Q i).expect v - (P i).expect v| ≤
        ((∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) *
          (Metric.diam (Set.range r) / (1 - dobrushin P)) := by
  obtain ⟨v, hv, hd⟩ := exists_poisson_diam_le hμ hq r
  refine ⟨v, fun Q ν hν ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · simpa only [sub_self, zero_add] using stationary_payoff_sub hμ hν r r v hv
  · rw [abs_sub_comm]
    exact (abs_expect_sub_expect_le_mul_diam (P i) (Q i) v).trans
      (mul_le_mul_of_nonneg_left hd (div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)))

/-- Bound the change in a stationary mean by the reward spread and weighted row errors. -/
theorem stationary_expect_sub_le_weighted (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν)
    (hq : dobrushin P < 1) (r : α → ℝ) :
    |ν.expect r - μ.expect r| ≤
      ν.expect (fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) /
        (1 - dobrushin P) * Metric.diam (Set.range r) := by
  rw [abs_sub_comm]
  exact (abs_expect_sub_expect_le_mul_diam μ ν r).trans
    (mul_le_mul_of_nonneg_right (stationary_dist_le_weighted hμ hν hq) Metric.diam_nonneg)

/-- Price row changes using only the baseline frequencies. The spread of the row
errors discounts the contraction gap because the new law may visit changed rows
more often. The alternative need not contract. -/
theorem stationary_dist_le_baseline (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν) :
    let e := fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2
    Metric.diam (Set.range e) < 1 - dobrushin P →
      (∑ i, |μ.pmf i - ν.pmf i|) / 2 ≤
        μ.expect e / (1 - dobrushin P - Metric.diam (Set.range e)) := by
  intro e hgap
  have hq : dobrushin P < 1 := sub_pos.mp (Metric.diam_nonneg.trans_lt hgap)
  have hw := (le_div_iff₀ (sub_pos.mpr hq)).mp (stationary_dist_le_weighted hμ hν hq)
  have he := abs_expect_sub_expect_le_mul_diam μ ν e
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  rw [mul_sub]
  exact sub_le_iff_le_add.mpr (hw.trans (by
    linarith only [(neg_le_abs _).trans he]))

/-- Forecast a stationary payoff change from baseline frequencies and a baseline
Poisson solution. The error is controlled by the spread of the one-step gains,
so a constant gain gives an exact forecast. Both rewards and rows may change. -/
theorem stationary_forecast_error_le (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν)
    (r t v : α → ℝ) {g : ℝ} (hv : ∀ i, r i + ((P i).expect v - v i) = g) :
    let e := fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2
    let gain := fun i ↦ t i - r i + ((Q i).expect v - (P i).expect v)
    Metric.diam (Set.range e) < 1 - dobrushin P →
      |ν.expect t - μ.expect r - μ.expect gain| ≤
        μ.expect e / (1 - dobrushin P - Metric.diam (Set.range e)) *
          Metric.diam (Set.range gain) := by
  intro e gain hgap
  rw [stationary_payoff_sub hμ hν r t v hv, abs_sub_comm]
  exact (abs_expect_sub_expect_le_mul_diam μ ν gain).trans
    (mul_le_mul_of_nonneg_right (stationary_dist_le_baseline hμ hν hgap) Metric.diam_nonneg)

/-- A state-dependent correction for changes in stationary frequencies. A score
with sufficiently small spread can be evaluated at the old law if the new law
pays the row costs. No small-spread assumption on the costs is required. -/
theorem stationary_score_le (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν)
    (hq : dobrushin P < 1) (score cost : α → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hcost : ∀ i, k * ((∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) ≤ cost i)
    (hscore : ∀ i j, score i - score j ≤ k * (1 - dobrushin P)) :
    μ.expect score ≤ ν.expect (fun i ↦ score i + cost i) := by
  let e := fun i ↦ (∑ j, |(P i).pmf j - (Q i).pmf j|) / 2
  have hw := (le_div_iff₀ (sub_pos.mpr hq)).mp (stationary_dist_le_weighted hμ hν hq)
  have hc : k * ν.expect e ≤ ν.expect cost := by
    change k • ν.expect e ≤ ν.expect cost
    rw [← expect_smul]
    exact ν.expect_mono _ _ hcost
  have hs := (le_abs_self _).trans
    (abs_expect_sub_expect_le_of_forall_sub_le μ ν score hscore)
  change μ.expect score ≤ ν.expect (score + cost)
  rw [expect_add, add_comm]
  apply sub_le_iff_le_add.mp
  rw [mul_left_comm] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hw hk).trans hc)

/-- A lower bound on every stationary payoff consistent with row uncertainty.
The nominal rows `R` need not be the baseline rows. A trial value `v` prices
the forecast error, while `k` prices the movement of state frequencies.
The payoff `t` may already include a recurring fee. -/
theorem stationary_payoff_lower_of_row_error
    (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν) (hq : dobrushin P < 1)
    (R : α → FinDist α) (ε t v score : α → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (herr : ∀ i, (∑ j, |(R i).pmf j - (Q i).pmf j|) / 2 ≤ ε i)
    (hscore : ∀ i j, score i - score j ≤ k * (1 - dobrushin P))
    (hprice : ∀ i, score i + k * ((∑ j, |(P i).pmf j - (R i).pmf j|) / 2 + ε i) ≤
      t i + ((R i).expect v - v i) - ε i * Metric.diam (Set.range v)) :
    μ.expect score ≤ ν.expect t := by
  let cost := fun i ↦ k * ((∑ j, |(P i).pmf j - (R i).pmf j|) / 2 + ε i)
  have hc (i) : k * ((∑ j, |(P i).pmf j - (Q i).pmf j|) / 2) ≤ cost i := by
    apply mul_le_mul_of_nonneg_left _ hk
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      abs_sub_le ((P i).pmf j) ((R i).pmf j) ((Q i).pmf j)
    rw [Finset.sum_add_distrib] at ht
    linarith only [ht, herr i]
  refine (stationary_score_le hμ hν hq score cost hk hc hscore).trans ?_
  calc
    _ ≤ ν.expect (fun i ↦ t i + ((Q i).expect v - v i)) := by
      apply ν.expect_mono
      intro i
      have he := (le_abs_self _).trans ((abs_expect_sub_expect_le_mul_diam (R i) (Q i) v).trans
        (mul_le_mul_of_nonneg_right (herr i) Metric.diam_nonneg))
      exact (hprice i).trans (by linarith only [he])
    _ = ν.expect t := by
      change ν.expect (t + fun i ↦ (Q i).expect v - v i) = _
      rw [expect_add, expect_drift_eq_zero hν, add_zero]

end

end MathEconLib.Probability.FinDist
