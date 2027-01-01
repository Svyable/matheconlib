/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.BudgetedEndpointIncrement
public import MathEconLib.Probability.FinDist.DeductibleSeverity

/-!
# A shared severity-calibration budget for finite deductible claims

Each exposure has its own fixed marginal scenario law, losses, and deductible.
The exact reduction concerns the sum of expected indemnities; no common joint
law, dependence assumption, insurance capital, or tail-risk conclusion is
needed. The calibration uncertainty here consists of a shared width constraint
and separate caps, not extra observed joint traces.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Sharp universal bound over jointly budgeted severity widths, using the
native expected deductible claim for each exposure. -/
theorem expectedDeductiblePortfolio_budget_iff
    (d : ι → FinDist α) (loss : ι → α → ℝ) (deductible : ι → ℝ)
    {G w c : ι → ℝ} {D W : ℝ}
    (hL : ∀ i x, 0 ≤ loss i x) (hw : ∀ i, 0 ≤ w i) :
    (∀ a b : ι → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ G i) →
      (∑ i, c i * (b i - a i)) ≤ D →
      (∑ i, w i * ((d i).expectedDeductibleClaim (loss i) (deductible i) (b i) -
        (d i).expectedDeductibleClaim (loss i) (deductible i) (a i))) ≤ W) ↔
    (∀ δ : ι → ℝ, (∀ i, 0 ≤ δ i ∧ δ i ≤ G i) →
      (∑ i, c i * δ i) ≤ D →
      (∑ i, w i * ((d i).expectedDeductibleClaim (loss i) (deductible i) (G i) -
        (d i).expectedDeductibleClaim (loss i) (deductible i) (G i - δ i))) ≤ W) :=
  MathEconLib.budgeted_endpoint_increment_iff
    (fun i ↦ (d i).convexOn_expectedDeductibleClaim (loss i) (deductible i) (G i))
    (fun i ↦ ((d i).monotone_expectedDeductibleClaim (loss i) (deductible i)
      (hL i)).monotoneOn (Set.Icc 0 (G i))) hw

end MathEconLib.Probability.FinDist
