/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import TradeReal

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.BilateralTrade

-- Check the public contract independently of the internal feasibility abbreviation.
example {n m : ℕ} (M : Mechanism Bool (Grid m) Bool) (σ : ∀ i, Grid n i → Grid m i)
    (ic : M.IsDSICWith (pref n) σ)
    (ir : DirectMechanism.IsExPostIR (env n) (M.comap σ)) (nd : M.IsNoDeficit) :
    ∃ (P : Mechanism Bool (Grid 2) Bool) (τ : ∀ i, Grid n i → Grid 2 i),
      P.IsBudgetBalanced ∧ P.IsDSICWith (pref n) τ ∧
      DirectMechanism.IsExPostIR (env n) (P.comap τ) ∧
      ∀ θ, (env n).totalValue θ ((M.comap σ).outcome θ) ≤
        (env n).totalValue θ ((P.comap τ).outcome θ) := by
  obtain ⟨p, h⟩ := dominated M σ ic ir nd
  exact ⟨posted 2 p, accept n (by decide) p, h⟩

example : Feasible 101 2 49 (·.IsBudgetBalanced) ∧ ¬ Feasible 101 1000 48 (·.IsNoDeficit) := by
  rw [(frontier 101 2 49 (by decide)).2, (frontier 101 1000 48 (by decide)).1]
  decide

example : Feasible 101 1 100 (·.IsBudgetBalanced) ∧ ¬ Feasible 101 1 99 (·.IsNoDeficit) := by
  rw [(frontier 101 1 100 (by decide)).2, (frontier 101 1 99 (by decide)).1]
  decide

example : Feasible 3 2 0 (·.IsBudgetBalanced) ∧ ¬ Feasible 4 2 0 (·.IsNoDeficit) := by
  rw [(frontier 3 2 0 (by decide)).2, (frontier 4 2 0 (by decide)).1]
  decide

example : Feasible 0 1 0 (·.IsBudgetBalanced) ∧ Feasible 1 2 0 (·.IsBudgetBalanced) := by
  rw [(frontier 0 1 0 (by decide)).2, (frontier 1 2 0 (by decide)).2]
  decide

-- A tie trades at the price. Rejection transfers nothing, including on unused reports.
example : ((posted 2 50).comap (accept 101 (by decide) 50)).outcome (pair 50 50) = true := by
  rw [posted_trade]
  decide

example (i : Bool) : (posted 3 50).transfer i (pair 2 1) = 0 := by
  simp [posted, pair]

#print axioms MathEconLib.Mechanism.BilateralTrade.dsic_comap
#print axioms MathEconLib.Mechanism.BilateralTrade.cross
#print axioms MathEconLib.Mechanism.BilateralTrade.cover
#print axioms MathEconLib.Mechanism.BilateralTrade.posted_balanced
#print axioms MathEconLib.Mechanism.BilateralTrade.posted_dsic
#print axioms MathEconLib.Mechanism.BilateralTrade.posted_ir
#print axioms MathEconLib.Mechanism.BilateralTrade.dominated
#print axioms MathEconLib.Mechanism.BilateralTrade.loss_iff
#print axioms MathEconLib.Mechanism.BilateralTrade.capacity
#print axioms MathEconLib.Mechanism.BilateralTrade.one_bound
#print axioms MathEconLib.Mechanism.BilateralTrade.attain
#print axioms MathEconLib.Mechanism.BilateralTrade.frontier
