/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Mechanism.BilateralTrade.Frontier

/-!
# Bilateral trade frontier contract and boundary checks
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.BilateralTrade

example (n m k : ℕ) (hm : 0 < m) :
    (Feasible n m k (·.IsNoDeficit) ↔ optimum n m ≤ k) ∧
    (Feasible n m k (·.IsBudgetBalanced) ↔ optimum n m ≤ k) :=
  @frontier n m k hm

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
