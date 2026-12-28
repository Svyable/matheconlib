/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.AssetMarket.ClaimPricing
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Finite mean-square hedging and arbitrage-free claim quotes

A physical finite probability law evaluates squared hedging residuals.
The native one-period market supplies linear delivery and cost; state
prices give the independent no-arbitrage condition on claim quotes.

A residual orthogonal to traded payoffs certifies the exact squared-loss
gap for every alternative hedge. With a unit cash delivery, adjusting
the cash holding to remove the residual mean converts squared loss to
residual variance. Zero squared loss under full physical support is
exact replication, so the replication-cost quote is the unique
admissible quote. Nonzero residuals need not have zero state-price
value: adjoining the claim at a quote is equivalent to adjoining its
unhedged residual at the quote minus hedge cost.

This is a finite one-period mean-square (or mean-variance) hedging
consumer of the native securities and claim-pricing APIs, not the
continuous-time Black–Scholes formula or a prescription for selecting a
price in an incomplete market. No unrestricted positive-state-price
property is inferred from variance minimization.
-/

@[expose] public noncomputable section

open MathEconLib.Probability BigOperators

namespace MathEconLib.AssetMarket.Market

variable {A Ω : Type*} [Fintype A] [Fintype Ω] (M : Market A Ω)

/-- Statewise unhedged claim delivery. -/
def hedgeResidual (y : Ω → ℝ) (θ : A → ℝ) : Ω → ℝ := y - M.delivery θ

/-- Expected squared delivery mismatch under the physical law. -/
def hedgeLoss (π : FinDist Ω) (y : Ω → ℝ) (θ : A → ℝ) : ℝ :=
  π.expect (fun ω ↦ (M.hedgeResidual y θ ω) ^ 2)

/-- Variance of unhedged delivery under the physical law, independent of
a constant shift in the residual. -/
def hedgeVariance (π : FinDist Ω) (y : Ω → ℝ) (θ : A → ℝ) : ℝ :=
  π.expect (fun ω ↦ (M.hedgeResidual y θ ω - π.expect (M.hedgeResidual y θ)) ^ 2)

/-- Orthogonality of the residual to every traded delivery gives the
exact squared-loss gap for every other portfolio. -/
theorem hedgeLoss_gap_of_orthogonal (π : FinDist Ω) (y : Ω → ℝ) (θ η : A → ℝ)
    (h : ∀ ξ, π.expect (fun ω ↦ M.hedgeResidual y θ ω * M.delivery ξ ω) = 0) :
    M.hedgeLoss π y η = M.hedgeLoss π y θ +
      π.expect (fun ω ↦ (M.delivery (θ - η) ω) ^ 2) := by
  have heq : (fun ω ↦ M.hedgeResidual y η ω ^ 2) =
      fun ω ↦ M.hedgeResidual y θ ω ^ 2 + M.delivery (θ - η) ω ^ 2 +
        2 * (M.hedgeResidual y θ ω * M.delivery (θ - η) ω) := by
    funext ω
    simp only [hedgeResidual, map_sub, Pi.sub_apply]
    ring
  unfold hedgeLoss
  rw [heq]
  change π.expect ((fun ω ↦ M.hedgeResidual y θ ω ^ 2) +
    (fun ω ↦ M.delivery (θ - η) ω ^ 2) +
    (fun ω ↦ 2 * (M.hedgeResidual y θ ω * M.delivery (θ - η) ω))) = _
  rw [FinDist.expect_add, FinDist.expect_add]
  have hmul : π.expect (fun ω ↦ 2 * (M.hedgeResidual y θ ω * M.delivery (θ - η) ω)) =
      2 * π.expect (fun ω ↦ M.hedgeResidual y θ ω * M.delivery (θ - η) ω) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  rw [hmul, h (θ - η), mul_zero, add_zero]

/-- The orthogonal hedge minimizes squared-loss over every native
portfolio, no constraint on portfolio weights. -/
theorem hedgeLoss_min_of_orthogonal (π : FinDist Ω) (y : Ω → ℝ) (θ η : A → ℝ)
    (h : ∀ ξ, π.expect (fun ω ↦ M.hedgeResidual y θ ω * M.delivery ξ ω) = 0) :
    M.hedgeLoss π y θ ≤ M.hedgeLoss π y η := by
  rw [M.hedgeLoss_gap_of_orthogonal π y θ η h]
  exact le_add_of_nonneg_right (π.expect_nonneg _ (fun _ ↦ sq_nonneg _))

/-- When the unit cash claim can be delivered, adjusting its holding by
the residual mean makes the square loss equal to residual variance. -/
theorem hedgeLoss_cash_adjust (π : FinDist Ω) (y : Ω → ℝ)
    (θ cash : A → ℝ) (hc : M.delivery cash = 1) :
    M.hedgeLoss π y (θ + π.expect (M.hedgeResidual y θ) • cash) =
      M.hedgeVariance π y θ := by
  unfold hedgeLoss hedgeVariance
  congr 1
  funext ω
  simp [hedgeResidual, map_add, map_smul, hc, sub_sub]

/-- In a cash-containing market, an orthogonal hedge also minimizes
residual variance among all portfolios. -/
theorem hedgeVariance_min_of_orthogonal (π : FinDist Ω) (y : Ω → ℝ)
    (θ η cash : A → ℝ) (hc : M.delivery cash = 1)
    (h : ∀ ξ, π.expect (fun ω ↦ M.hedgeResidual y θ ω * M.delivery ξ ω) = 0) :
    M.hedgeVariance π y θ ≤ M.hedgeVariance π y η := by
  have hm : π.expect (M.hedgeResidual y θ) = 0 := by
    simpa only [hc, Pi.one_apply, mul_one] using h cash
  have he : M.hedgeVariance π y θ = M.hedgeLoss π y θ := by
    simp [hedgeVariance, hedgeLoss, hm]
  rw [he, ← M.hedgeLoss_cash_adjust π y η cash hc]
  exact M.hedgeLoss_min_of_orthogonal π y θ _ h

/-- Adding any amount of a unit cash delivery leaves residual variance
unchanged. -/
theorem hedgeVariance_cash_shift (π : FinDist Ω) (y : Ω → ℝ)
    (θ cash : A → ℝ) (hc : M.delivery cash = 1) (t : ℝ) :
    M.hedgeVariance π y (θ + t • cash) = M.hedgeVariance π y θ := by
  have he : M.hedgeResidual y (θ + t • cash) =
      M.hedgeResidual y θ - (fun _ ↦ t) := by
    funext ω
    simp [hedgeResidual, map_add, map_smul, hc, sub_sub]
  have hm : π.expect (M.hedgeResidual y θ - (fun _ ↦ t)) =
      π.expect (M.hedgeResidual y θ) - t := by
    change π.expect (fun ω ↦ M.hedgeResidual y θ ω - t) = _
    rw [FinDist.expect_sub, FinDist.expect_const]
  unfold hedgeVariance
  rw [he, hm]
  apply congrArg π.expect
  funext ω
  simp only [Pi.sub_apply]
  ring

/-- If the unit cash delivery has nonzero cost, identical residual variance
is compatible with every hedge cost. Variance alone therefore cannot
select a no-arbitrage claim quote. -/
theorem exists_same_hedgeVariance_any_cost (π : FinDist Ω) (y : Ω → ℝ)
    (θ cash : A → ℝ) (hc : M.delivery cash = 1) (hp : M.cost cash ≠ 0) (r : ℝ) :
    ∃ η, M.hedgeVariance π y η = M.hedgeVariance π y θ ∧ M.cost η = r := by
  let t := (r - M.cost θ) / M.cost cash
  refine ⟨θ + t • cash, M.hedgeVariance_cash_shift π y θ cash hc t, ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  dsimp [t]
  field_simp [hp]
  ring

/-- Under a fully supported physical law, zero squared residual is exact
replication in the native market. -/
theorem hedgeLoss_zero_iff_delivery (π : FinDist Ω) (hπ : ∀ ω, 0 < π.pmf ω)
    (y : Ω → ℝ) (θ : A → ℝ) :
    M.hedgeLoss π y θ = 0 ↔ M.delivery θ = y := by
  rw [hedgeLoss, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  constructor
  · intro hz
    have hn : ∀ ω ∈ Finset.univ, 0 ≤ π.pmf ω * (M.hedgeResidual y θ ω) ^ 2 :=
      fun ω _ ↦ mul_nonneg (π.nonneg ω) (sq_nonneg _)
    funext ω
    have ht := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hz ω (Finset.mem_univ ω)
    have hs := (mul_eq_zero.mp ht).resolve_left (hπ ω).ne'
    dsimp [hedgeResidual] at hs
    nlinarith only [hs]
  · intro hd
    simp [hedgeResidual, hd]

/-- Zero squared loss fixes the unique arbitrage-free quote whenever the
original market is free of arbitrage. -/
theorem noArbitrage_quote_of_zero_hedgeLoss (hM : M.NoArbitrage)
    (π : FinDist Ω) (hπ : ∀ ω, 0 < π.pmf ω) (y : Ω → ℝ) (θ : A → ℝ)
    (hzero : M.hedgeLoss π y θ = 0) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔ r = M.cost θ :=
  M.noArbitrage_adjoinClaim_iff_of_delivery_eq hM
    ((M.hedgeLoss_zero_iff_delivery π hπ y θ).mp hzero) r

omit [Fintype Ω] in
/-- Hedging shifts the admissible quote set by the cost of the hedge,
without removing the independent state-price value of its residual. -/
theorem noArbitrage_quote_iff_residual [Finite Ω] (y : Ω → ℝ) (θ : A → ℝ) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔
      (M.adjoinClaim (M.hedgeResidual y θ) (r - M.cost θ)).NoArbitrage := by
  let := Fintype.ofFinite Ω
  rw [M.noArbitrage_adjoinClaim_iff, M.noArbitrage_adjoinClaim_iff]
  constructor
  · rintro ⟨q, hq, hp, hr⟩
    refine ⟨q, hq, hp, ?_⟩
    rw [hedgeResidual, dotProduct_sub, ← hp θ, hr]
  · rintro ⟨q, hq, hp, hr⟩
    rw [hedgeResidual, dotProduct_sub, ← hp θ] at hr
    exact ⟨q, hq, hp, by linarith⟩

end MathEconLib.AssetMarket.Market
