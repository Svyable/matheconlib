/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardCovariance
public import MathEconLib.Probability.FinDist.Map
public import MathEconLibExamples.AssetPricing.CovariancePricing
public import MathEconLibExamples.AssetPricing.TwoFundFrontier
import Mathlib.Tactic.Ring

/-!
# Mean–variance pricing of persistent excess returns

Represent a stream by its gain plus the innovation of its Poisson potential.
For fixed positions in a stationary chain, this preserves the mean and replaces
daily covariance by the asymptotic covariance per period. The market assumptions
are those of the unrestricted excess-payoff model.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.MarkovPricing

open MathEconLib MathEconLib.Preferences MathEconLib.Probability FinDist
open MathEconLibExamples.PortfolioAllocation MathEconLibExamples.TwoFundFrontier

variable {α I : Type*} [Fintype α] [DecidableEq α] (μ : FinDist α) (P : α → FinDist α)

/-- Distribution of consecutive states. -/
def edges : FinDist (α × α) := finMixture μ fun i ↦ (P i).map (Prod.mk i)

/-- Static representation of a gain and its exposure to transitions. -/
def exposure (g : ℝ) (v : α → ℝ) (e : α × α) : ℝ := g + surprise P v e.1 e.2

theorem edge_mean (f : α × α → ℝ) :
    mean (edges μ P) f = μ.expect fun i ↦ (P i).expect fun j ↦ f (i, j) := by
  change (edges μ P).expect f = _
  simp only [edges, expect_finMixture, expect_map, Function.comp_def]

theorem exposure_mean (g : ℝ) (v : α → ℝ) :
    mean (edges μ P) (exposure P g v) = g := by
  rw [edge_mean]
  simp only [exposure, surprise, expect_const_add, expect_sub, expect_const, sub_self, add_zero]

theorem exposure_cov (g h : ℝ) (v w : α → ℝ) :
    cov (edges μ P) (exposure P g v) (exposure P h w) = rewardCov μ P v w := by
  let π := edges μ P
  have centered (x y : α × α → ℝ) :
      cov π x y = mean π ((x - fun _ ↦ mean π x) * (y - fun _ ↦ mean π y)) := by
    change mean π (x * y) - mean π x * mean π y = _
    rw [sub_mul, mul_sub, mul_sub]
    have k (a : ℝ) (z : α × α → ℝ) : mean π ((fun _ ↦ a) * z) = a * mean π z :=
      map_smul (mean π) a z
    rw [map_sub, map_sub, map_sub, mul_comm x (fun _ ↦ mean π y), k, k, k]
    have e (a : ℝ) : mean π (fun _ ↦ a) = a := π.expect_const a
    rw [e]
    ring
  rw [centered, exposure_mean, exposure_mean, edge_mean]
  simp only [Pi.mul_apply, Pi.sub_apply, exposure, add_sub_cancel_left, rewardCov]

/-- Risk penalty per period for a fixed position in a persistent stream. -/
theorem exposure_score (γ g : ℝ) (v : α → ℝ) :
    score (edges μ P) γ (exposure P g v) = g - γ / 2 * rewardCov μ P v v := by
  rw [score, exposure_mean, exposure_cov]

/-- Market clearing implies the long-run CAPM identity even at zero market variance. -/
theorem long_run_capm [Fintype I] [Nonempty I] {γ : I → ℝ} {x : I → α × α → ℝ}
    {S : Submodule ℝ (α × α → ℝ)} {g h : ℝ} {v w : α → ℝ}
    (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score (edges μ P) (γ i))) (S : Set (α × α → ℝ)))
    (clear : ∑ i, x i = exposure P g v) (hd : exposure P h w ∈ S) :
    h * rewardCov μ P v v = g * rewardCov μ P v w := by
  simpa only [exposure_mean, exposure_cov] using capm (edges μ P) hγ hopt clear hd

/-- Interpolating potentials attains any target gain from two solved targets. -/
theorem long_run_two_fund {b : α × α → ℝ} {S : Submodule ℝ (α × α → ℝ)}
    {g h : ℝ} {v w : α → ℝ}
    (hx : exposure P g v ∈ optimal (edges μ P) b S g)
    (hy : exposure P h w ∈ optimal (edges μ P) b S h) (hne : h ≠ g) (r : ℝ) :
    exposure P r (v + ((r - g) / (h - g)) • (w - v)) ∈ optimal (edges μ P) b S r := by
  have e : exposure P r (v + ((r - g) / (h - g)) • (w - v)) =
      blend g h r (exposure P g v) (exposure P h w) := by
    funext ⟨i,j⟩
    have sub : (P i).expect (w - v) = (P i).expect w - (P i).expect v :=
      (P i).expect_sub w v
    simp only [exposure, surprise, blend, expect_add, expect_smul, sub,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have ht := div_mul_cancel₀ (r - g) (sub_ne_zero.mpr hne)
    linarith only [ht]
  rw [e]
  exact two_fund hx hy hne r

/-- When the streams satisfy their Poisson equations, the covariance used
for pricing is the limit of the polarized cumulative centered earnings. -/
theorem exposure_cov_rate (hμ : finMixture μ P = μ) {r s v w : α → ℝ} {g h : ℝ}
    (hv : ∀ i, 0 < μ.pmf i → r i + ((P i).expect v - v i) = g)
    (hw : ∀ i, 0 < μ.pmf i → s i + ((P i).expect w - w i) = h) :
    let c := fun i ↦ r i - g
    let d := fun i ↦ s i - h
    Filter.Tendsto (fun n : ℕ ↦
      (rewardSecond μ P (c + d) n - rewardSecond μ P c n - rewardSecond μ P d n) /
        (2 * n)) Filter.atTop (nhds (cov (edges μ P) (exposure P g v) (exposure P h w))) := by
  intro c d
  rw [exposure_cov]
  apply reward_covariance_rate hμ
  · intro i hi
    unfold c
    linarith only [hv i hi]
  · intro i hi
    unfold d
    linarith only [hw i hi]

end MathEconLibExamples.MarkovPricing
