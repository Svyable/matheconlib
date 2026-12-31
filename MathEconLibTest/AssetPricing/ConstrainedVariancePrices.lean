/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.ConstrainedVariancePrices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Constrained variance price controls

Two equally likely states and opposite zero-mean unit-variance assets.
The first asset's cap is one quarter. The optimal variance is one quarter
rather than zero, the cap price is two, and the budget multiplier is
negative one. The mean row is redundant; this is a rank-deficient example.

A zero covariance matrix with identical constant assets gives multiple
optimal budgets, even with a binding zero capacity row. A third control
prices an impossible positive target when both asset means are zero.
-/

@[expose] public noncomputable section
open MathEconLib.Probability
open MathEconLib.Optimization.FiniteLP
open MathEconLibExamples.PortfolioAllocation
open MathEconLibExamples.ConstrainedFrontier
open MathEconLibExamples.ConstrainedVariancePrices
open Matrix BigOperators

namespace MathEconLibTest.ConstrainedVariancePrices

def π : FinDist Bool := FinDist.uniform

def assets (i s : Bool) : ℝ := if i = s then -1 else 1

def exposure (_ : Unit) (i : Bool) : ℝ := if i then 0 else 1

def cap (_ : Unit) : ℝ := 1/4

def weights (i : Bool) : ℝ := if i then 3/4 else 1/4

def p (_ : Unit) : ℝ := 2

def q : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => -1) (fun _ => 0)

theorem mean_zero (i : Bool) : mean π (assets i) = 0 := by
  cases i <;> norm_num [mean, π, assets, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    Fintype.sum_bool]

theorem concrete_risk :
    cov π (payoff assets weights) (payoff assets weights) = 1/4 := by
  norm_num [cov, mean, payoff, π, assets, weights, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool]

theorem gradient_values :
    gradient π assets (payoff assets weights) false = 1 ∧
    gradient π assets (payoff assets weights) true = -1 := by
  norm_num [gradient, cov, mean, payoff, π, assets, weights, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool]

/-- A genuinely binding capacity price certifies optimality. -/
theorem binding_certificate :
    Balanced exposure cap (balanceRows π assets) (balanceTarget 0) weights ∧
      Supports exposure (balanceRows π assets)
        (gradient π assets (payoff assets weights)) p q ∧
      dotProduct (gradient π assets (payoff assets weights)) weights =
        dotProduct cap p + dotProduct (balanceTarget 0) q := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i
    cases i <;> norm_num [weights]
  · intro k
    change (∑ i : Bool, exposure k i * weights i) ≤ cap k
    norm_num [exposure,weights,cap,Fintype.sum_bool]
  · rintro (_ | _)
    · norm_num [balanceRows,balanceTarget,Matrix.mulVec,dotProduct,weights,Fintype.sum_bool]
    · norm_num [balanceRows,balanceTarget,Matrix.mulVec,dotProduct,mean_zero,
        weights,Fintype.sum_bool]
  · intro k
    norm_num [p]
  · intro i
    change gradient π assets (payoff assets weights) i ≤
      (∑ k : Unit, exposure k i * p k) +
        ∑ j : Unit ⊕ Unit, balanceRows π assets j i * q j
    cases i <;>
      norm_num [gradient_values.1,gradient_values.2,exposure,p,balanceRows,q,
        Fintype.sum_sum_type,mean_zero]
  · norm_num [dotProduct,gradient_values.1,gradient_values.2,weights,cap,p,q,
      balanceTarget,Fintype.sum_sum_type,Fintype.sum_bool]

/-- Feasibility forces all zero-objective supporting bills nonnegative. -/
theorem feasible_price_control (p' : Unit → ℝ) (q' : Unit ⊕ Unit → ℝ)
    (hs : Supports exposure (balanceRows π assets) 0 p' q') :
    0 ≤ dotProduct cap p' + dotProduct (balanceTarget 0) q' :=
  (nonempty_iff_prices π assets exposure cap 0).mp
    ((nonempty_iff_balanced π assets exposure cap 0).mpr ⟨weights,binding_certificate.1⟩)
    p' q' hs

/-- Apply the actual native optimality theorem, not merely the arithmetic. -/
theorem binding_optimum (y : Bool → ℝ)
    (hy : y ∈ attainable π assets exposure cap 0) : 1/4 ≤ cov π y y := by
  have h := (optimal_iff_prices π assets exposure cap 0 binding_certificate.1).mpr
    ⟨p,q,binding_certificate.2⟩
  simpa [concrete_risk] using h y hy

def constantAssets (_ _ : Bool) : ℝ := 1

def pointWeight (k i : Bool) : ℝ := if i = k then 1 else 0

theorem covariance_zero (i j : Bool) : cov π (constantAssets i) (constantAssets j) = 0 := by
  norm_num [cov,mean,constantAssets,π,FinDist.expect_eq_sum,FinDist.uniform_pmf,
    Fintype.sum_bool]

private theorem constant_feasible (k : Bool) :
    Balanced (0 : Matrix Unit Bool ℝ) 0 (balanceRows π constantAssets) (balanceTarget 1)
      (pointWeight k) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    cases i <;> cases k <;> norm_num [pointWeight]
  · intro j
    norm_num [Matrix.mulVec,dotProduct]
  · rintro (_ | _) <;> cases k <;>
      norm_num [balanceRows,balanceTarget,Matrix.mulVec,dotProduct,pointWeight,
        mean,constantAssets,π,FinDist.expect_eq_sum,FinDist.uniform_pmf,Fintype.sum_bool]

/-- Zero gradient admits the all-zero supporting multipliers at either
endpoint, with the zero capacity row binding. -/
theorem zero_prices (k : Bool) :
    Supports (0 : Matrix Unit Bool ℝ) (balanceRows π constantAssets)
      (gradient π constantAssets (payoff constantAssets (pointWeight k))) 0 0 ∧
    dotProduct (gradient π constantAssets (payoff constantAssets (pointWeight k)))
      (pointWeight k) = dotProduct (0 : Unit → ℝ) 0 + dotProduct (balanceTarget 1) 0 := by
  have hg (i : Bool) :
      gradient π constantAssets (payoff constantAssets (pointWeight k)) i = 0 := by
    cases k <;> cases i <;>
      norm_num [gradient,cov,mean,payoff,pointWeight,constantAssets,π,
        FinDist.expect_eq_sum,FinDist.uniform_pmf,Fintype.sum_bool]
  refine ⟨⟨fun _ => le_rfl,?_⟩,?_⟩
  · intro i
    change gradient π constantAssets (payoff constantAssets (pointWeight k)) i ≤
      (∑ j : Unit, (0 : ℝ) * 0) + ∑ j : Unit ⊕ Unit, balanceRows π constantAssets j i * 0
    simp [hg]
  · simp [dotProduct,hg]

/-- Same payoff, two distinct optimal weight vectors, zero covariance
rank, and a capacity row with no strictly feasible point. -/
theorem zero_rank_ties :
    ∃ w v : Bool → ℝ, w ≠ v ∧
      Balanced (0 : Matrix Unit Bool ℝ) 0 (balanceRows π constantAssets)
        (balanceTarget 1) w ∧
      Balanced (0 : Matrix Unit Bool ℝ) 0 (balanceRows π constantAssets)
        (balanceTarget 1) v ∧
      (∀ y ∈ attainable π constantAssets (0 : Matrix Unit Bool ℝ) 0 1,
        cov π (payoff constantAssets w) (payoff constantAssets w) ≤ cov π y y) ∧
      (∀ y ∈ attainable π constantAssets (0 : Matrix Unit Bool ℝ) 0 1,
        cov π (payoff constantAssets v) (payoff constantAssets v) ≤ cov π y y) := by
  refine ⟨pointWeight false,pointWeight true,?_,constant_feasible false,
    constant_feasible true,?_,?_⟩
  · intro h
    have h' := congrFun h false
    norm_num [pointWeight] at h'
  · intro y _
    have hz : cov π (payoff constantAssets (pointWeight false))
        (payoff constantAssets (pointWeight false)) = 0 := by
      norm_num [cov,mean,payoff,constantAssets,pointWeight,π,FinDist.expect_eq_sum,
        FinDist.uniform_pmf,Fintype.sum_bool]
    rw [hz]
    exact variance_nonneg π y
  · intro y _
    have hz : cov π (payoff constantAssets (pointWeight true))
        (payoff constantAssets (pointWeight true)) = 0 := by
      norm_num [cov,mean,payoff,constantAssets,pointWeight,π,FinDist.expect_eq_sum,
        FinDist.uniform_pmf,Fintype.sum_bool]
    rw [hz]
    exact variance_nonneg π y

/-- Infeasible target with a genuine negative native LP bill. -/
theorem target_infeasible :
    ¬ (attainable π assets exposure cap 1).Nonempty := by
  apply (empty_iff_negative_bill π assets exposure cap 1).mpr
  let q' : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have hs : Supports exposure (balanceRows π assets) 0 0 q' := by
    refine ⟨fun _ => le_rfl,fun i => ?_⟩
    change 0 ≤ (∑ k : Unit, exposure k i * 0) +
      ∑ j : Unit ⊕ Unit, balanceRows π assets j i * q' j
    norm_num [balanceRows,q',Fintype.sum_sum_type,mean_zero]
  refine ⟨0,q',hs,?_⟩
  norm_num [dotProduct,balanceTarget,q',Fintype.sum_sum_type]

end MathEconLibTest.ConstrainedVariancePrices
