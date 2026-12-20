/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Mechanism.BilateralTrade.Dominance

/-!
# Bilateral trade dominance contract and boundary checks
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.BilateralTrade

example {n m : ℕ} (M : Mechanism Bool (Grid m) Bool) (σ : ∀ i, Grid n i → Grid m i)
    (ic : M.IsDSICWith (pref n) σ)
    (ir : DirectMechanism.IsExPostIR (env n) (M.comap σ)) (nd : M.IsNoDeficit) :
    ∃ p : ℕ, (posted 2 p).IsBudgetBalanced ∧
      (posted 2 p).IsDSICWith (pref n) (accept n (by decide : 0 < 2) p) ∧
      DirectMechanism.IsExPostIR (env n) ((posted 2 p).comap (accept n (by decide) p)) ∧
      ∀ θ, (env n).totalValue θ ((M.comap σ).outcome θ) ≤
        (env n).totalValue θ (((posted 2 p).comap (accept n (by decide) p)).outcome θ) :=
  @dominated n m M σ ic ir nd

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

-- A tie trades at the price. Rejection transfers nothing, including on unused reports.
example : ((posted 2 50).comap (accept 101 (by decide) 50)).outcome (pair 50 50) = true := by
  rw [posted_trade]
  decide

example (i : Bool) : (posted 3 50).transfer i (pair 2 1) = 0 := by
  simp [posted, pair]
