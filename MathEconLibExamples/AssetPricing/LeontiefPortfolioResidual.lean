/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.LeontiefPortfolio
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residual certificates and batched valuation of Leontief orders

Use the existing induced network portfolio, not a second account model.
An approximate adjoint contributes exactly its residual propagated through the
inverse. The capital-budget certificate can therefore include a computed error
tariff. Solving the adjoint once per scenario validates every payoff profile.
All cash flows are net margins in common welfare units.
-/

@[expose] public section

namespace MathEconLibExamples.NetworkPortfolio.Economy

open Matrix MathEconLib MathEconLib.Preferences MathEconLib.Probability
open MathEconLibExamples.PortfolioAllocation

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
variable (e : Economy Ω I J) (L : Matrix J J ℝ) (m : J → ℝ)
  (D : J → I → Ω → ℝ)

section Residual

variable (A : Matrix J J ℝ)

/-- The signed balance residual of a candidate final-order price. -/
noncomputable def orderResidual (x : I → ℝ) (v : Ω → ℝ) (p : J → ℝ) : J → ℝ :=
  (fun j ↦ m j * e.valueAt L m D x j v) + p ᵥ* A - p

variable [DecidableEq J]

/-- The residual propagated through the inverse is exactly the price error,
not merely a norm bound. Only the right inverse equation is needed. -/
theorem orderPrice_error (hR : (1 - A) * L = 1)
    (x : I → ℝ) (v : Ω → ℝ) (p : J → ℝ) :
    e.orderPrice L m D x v - p = e.orderResidual L m D A x v p ᵥ* L := by
  have hr : e.orderResidual L m D A x v p =
      (fun j ↦ m j * e.valueAt L m D x j v) - p ᵥ* (1 - A) := by
    rw [orderResidual, vecMul_sub, vecMul_one]
    abel
  rw [hr, sub_vecMul, vecMul_vecMul, hR, vecMul_one, orderPrice]

omit [DecidableEq J] in
/-- A project valuation using candidate final-order prices. The direct term
continues to use the risk of the actual induced portfolio. -/
noncomputable def approximatePrice (x : I → ℝ) (p : (Ω → ℝ) → J → ℝ)
    (i : I) : ℝ :=
  (∑ j, e.valueAt L m D x j (e.impact j i)) + ∑ k, p (D k i) k

/-- The exact scalar project-price error is the sum of the residual charges. -/
theorem induced_price_error (hR : (1 - A) * L = 1) (x : I → ℝ)
    (p : (Ω → ℝ) → J → ℝ) (i : I) :
    (e.induced L m D).price x i - e.approximatePrice L m D x p i =
      ∑ k, (e.orderResidual L m D A x (D k i) (p (D k i)) ᵥ* L) k := by
  rw [price_induced, approximatePrice, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact congrFun (e.orderPrice_error L m D A hR x (D k i) (p (D k i))) k

omit [DecidableEq J] in
/-- A conservative computable error allowance for a candidate project price. -/
noncomputable def residualTariff (x : I → ℝ) (p : (Ω → ℝ) → J → ℝ)
    (i : I) : ℝ :=
  ∑ k, ∑ j, |e.orderResidual L m D A x (D k i) (p (D k i)) j| * |L j k|

/-- The tariff bounds the error even for signed response coefficients. -/
theorem abs_induced_price_error_le (hR : (1 - A) * L = 1) (x : I → ℝ)
    (p : (Ω → ℝ) → J → ℝ) (i : I) :
    |(e.induced L m D).price x i - e.approximatePrice L m D x p i| ≤
      e.residualTariff L m D A x p i := by
  rw [induced_price_error _ _ _ _ _ hR]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  change |∑ j, e.orderResidual L m D A x (D k i) (p (D k i)) j * L j k| ≤ _
  simpa only [abs_mul] using
    Finset.abs_sum_le_sum_abs (fun j ↦
      e.orderResidual L m D A x (D k i) (p (D k i)) j * L j k) Finset.univ

/-- The existing capital-budget regret certificate accepts approximate
order prices after adding the residual tariff times the actual trade size. -/
theorem budget_bound_residual (hR : (1 - A) * L = 1) (x y cost ε : I → ℝ)
    (p : (Ω → ℝ) → J → ℝ) (B priceK : ℝ) (hK : 0 ≤ priceK)
    (hy : ∑ i, y i * cost i ≤ B)
    (h : ∀ i, (y i - x i) * (e.approximatePrice L m D x p i - priceK * cost i) ≤ ε i) :
    (e.induced L m D).welfare y - (e.induced L m D).welfare x ≤
      (∑ i, (ε i + |y i - x i| * e.residualTariff L m D A x p i)) +
        priceK * (B - ∑ i, x i * cost i) - (e.induced L m D).charge (y - x) := by
  apply (e.induced L m D).budget_bound x y cost _ B priceK hK hy
  intro i
  have he := e.abs_induced_price_error_le L m D A hR x p i
  have hm : (y i - x i) *
      ((e.induced L m D).price x i - e.approximatePrice L m D x p i) ≤
      |y i - x i| * e.residualTariff L m D A x p i := by
    calc
      _ ≤ |(y i - x i) *
          ((e.induced L m D).price x i - e.approximatePrice L m D x p i)| :=
        le_abs_self _
      _ = _ * _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  linarith only [hm, h i]

end Residual

section Batch

/-- Marginal welfare of a unit supplier margin in a given scenario,
evaluated after all induced risks are included. -/
noncomputable def stateMarginal (x : I → ℝ) (s : Ω) (j : J) : ℝ :=
  m j * (1 - e.risk j *
    ((e.base j + (e.induced L m D).flow x j) s -
      mean e.law (e.base j + (e.induced L m D).flow x j)))

/-- Scenario weights reproduce the actual marginal functional on every
state-payoff profile. -/
theorem stateMarginal_expect (x : I → ℝ) (j : J) (v : Ω → ℝ) :
    m j * e.valueAt L m D x j v =
      e.law.expect (fun s ↦ e.stateMarginal L m D x s j * v s) := by
  let X := e.base j + (e.induced L m D).flow x j
  have h : (fun s ↦ e.stateMarginal L m D x s j * v s) =
      m j • (v - e.risk j • (X * v - mean e.law X • v)) := by
    funext s
    simp only [stateMarginal, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    change m j * (1 - e.risk j * (X s - mean e.law X)) * v s = _
    ring
  rw [h]
  change m j * (mean e.law v - e.risk j *
    (mean e.law (X * v) - mean e.law X * mean e.law v)) = mean e.law _
  rw [map_smul, map_sub, map_smul, map_sub, map_smul]
  simp only [smul_eq_mul]

/-- A single vector per scenario prices arbitrary final-order profiles. -/
noncomputable def batchedOrderPrice (p : Ω → J → ℝ) (v : Ω → ℝ) : J → ℝ :=
  fun j ↦ e.law.expect (fun s ↦ p s j * v s)

omit [Fintype I] in
/-- Finite scenario averaging commutes with the network row action. -/
theorem batched_vecMul (A : Matrix J J ℝ) (p : Ω → J → ℝ) (v : Ω → ℝ) :
    e.batchedOrderPrice p v ᵥ* A = e.batchedOrderPrice (fun s ↦ p s ᵥ* A) v := by
  ext j
  simp only [batchedOrderPrice, vecMul, dotProduct, FinDist.expect_eq_sum, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The residual for any profile is exactly the average of the per-scenario
adjoint residual against that profile. This avoids solving anew per project. -/
theorem orderResidual_batched (A : Matrix J J ℝ) (x : I → ℝ)
    (p : Ω → J → ℝ) (v : Ω → ℝ) (j : J) :
    e.orderResidual L m D A x v (e.batchedOrderPrice p v) j =
      e.law.expect (fun s ↦
        (e.stateMarginal L m D x s j + (p s ᵥ* A) j - p s j) * v s) := by
  simp only [orderResidual, Pi.add_apply, Pi.sub_apply, stateMarginal_expect, batched_vecMul]
  change mean e.law (fun s ↦ e.stateMarginal L m D x s j * v s) +
    mean e.law (fun s ↦ (p s ᵥ* A) j * v s) -
    mean e.law (fun s ↦ p s j * v s) = mean e.law _
  rw [← map_add, ← map_sub]
  congr 1
  funext s
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

variable [DecidableEq J]

/-- Verification of one adjoint balance per scenario certifies all order
profiles at once. This is a consumer of the exact residual theorem. -/
theorem orderPrice_batched (A : Matrix J J ℝ) (hR : (1 - A) * L = 1)
    (x : I → ℝ) (p : Ω → J → ℝ)
    (hp : ∀ s, p s = e.stateMarginal L m D x s + p s ᵥ* A) (v : Ω → ℝ) :
    e.orderPrice L m D x v = e.batchedOrderPrice p v := by
  apply sub_eq_zero.mp
  rw [e.orderPrice_error L m D A hR]
  have hr : e.orderResidual L m D A x v (e.batchedOrderPrice p v) = 0 := by
    ext j
    rw [orderResidual_batched]
    have he : (fun s ↦
        (e.stateMarginal L m D x s j + (p s ᵥ* A) j - p s j) * v s) = 0 := by
      funext s
      have hs := congrFun (hp s).symm j
      change e.stateMarginal L m D x s j + (p s ᵥ* A) j = p s j at hs
      simp [hs]
    rw [he]
    exact (mean e.law).map_zero
  rw [hr, zero_vecMul]

end Batch

end MathEconLibExamples.NetworkPortfolio.Economy

namespace MathEconLibExamples.NetworkPortfolio

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

/-- Larger cash payoffs can reduce mean-variance welfare: equal weights on
(0,4) and then (0,5), at unit risk aversion, give a loss of exactly 5/8. -/
theorem pointwise_cash_risk :
    let before : Bool → ℝ := fun s ↦ if s then 4 else 0
    let after : Bool → ℝ := fun s ↦ if s then 5 else 0
    (∀ s, before s ≤ after s) ∧
      score prior 1 after - score prior 1 before = -(5 / 8 : ℝ) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · cases s <;> norm_num
  · norm_num [score, cov, mean, prior, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]

end MathEconLibExamples.NetworkPortfolio
