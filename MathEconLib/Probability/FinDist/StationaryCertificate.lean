/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StationarySensitivity

/-!
# Certificates for stationary rewards from a trial law and potential

For any trial law and state values, correct each reward by the expected drift
of the state values. The error in its trial mean is bounded by the product of
the trial law's stationarity residual and the corrected reward spread, divided
by the contraction gap. Either an exact law or an exact potential removes the
error. Both the estimate and its error bound can be evaluated without the
stationary law.

## Main statements

* `FinDist.stationary_reward_error_le`: A two-sided certificate for any trial pair.
* `FinDist.stationary_reward_gt_iff`: Every strict improvement admits a certificate.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {P : α → FinDist α} {μ : FinDist α}

/-- Immediate reward plus the expected change in a trial potential. -/
def driftReward (P : α → FinDist α) (r v : α → ℝ) (i : α) : ℝ :=
  r i + ((P i).expect v - v i)

/-- Correcting by a drift leaves the stationary mean unchanged. -/
theorem expect_driftReward (hμ : finMixture μ P = μ) (r v : α → ℝ) :
    μ.expect (driftReward P r v) = μ.expect r := by
  change μ.expect (r + fun i ↦ (P i).expect v - v i) = _
  rw [expect_add, expect_drift_eq_zero hμ, add_zero]

variable [Nonempty α]

/-- An error radius computed from a trial law and the spread of corrected rewards. -/
def stationaryRewardRadius (P : α → FinDist α) (ξ : FinDist α) (r v : α → ℝ) : ℝ :=
  ((∑ i, |(finMixture ξ P).pmf i - ξ.pmf i|) / 2) / (1 - dobrushin P) *
    Metric.diam (Set.range (driftReward P r v))

/-- A small stationarity residual and a small corrected spread multiply.
The trial law can, for instance, be the population before a policy change. -/
theorem stationary_reward_error_le (hμ : finMixture μ P = μ) (hq : dobrushin P < 1)
    (ξ : FinDist α) (r v : α → ℝ) :
    |μ.expect r - ξ.expect (driftReward P r v)| ≤ stationaryRewardRadius P ξ r v := by
  rw [← expect_driftReward hμ r v]
  exact (abs_expect_sub_expect_le_mul_diam μ ξ _).trans
    (mul_le_mul_of_nonneg_right (stationary_dist_le_residual hμ hq ξ) Metric.diam_nonneg)

/-- For any fixed trial population, a stationary mean exceeds a benchmark exactly
when some trial potential certifies it. A Poisson solution attains zero radius. -/
theorem stationary_reward_gt_iff (hμ : finMixture μ P = μ) (hq : dobrushin P < 1)
    (ξ : FinDist α) (r : α → ℝ) (b : ℝ) :
    b < μ.expect r ↔ ∃ v : α → ℝ,
      b < ξ.expect (driftReward P r v) - stationaryRewardRadius P ξ r v := by
  constructor
  · intro hb
    obtain ⟨v, hv, _⟩ := exists_poisson_diam_le hμ hq r
    have he : driftReward P r v = fun _ ↦ μ.expect r := funext hv
    exact ⟨v, by simpa [stationaryRewardRadius, he, expect_const] using hb⟩
  · rintro ⟨v, hv⟩
    have hl := (abs_le.mp (stationary_reward_error_le hμ hq ξ r v)).1
    linarith only [hv, hl]

end MathEconLib.Probability.FinDist
