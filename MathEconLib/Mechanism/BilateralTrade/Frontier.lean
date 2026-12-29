/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.BilateralTrade.Dominance
import Mathlib.Tactic.Linarith

/-!
# Exact worst-case loss in deterministic bilateral trade

On a grid of n consecutive ticks, `frontier` gives the least additive welfare
loss under no deficit and under exact budget balance. A single message forces
a constant decision. With at least two messages, `dominated` reduces the lower
bound to a single price and `attain` implements the matching price.
-/

@[expose] public noncomputable section

namespace MathEconLib.Mechanism.BilateralTrade

variable {n m : ℕ} (D : DirectMechanism Bool (Grid n) Bool)

/-- Every alternative allocation gains at most k ticks over prescribed play. -/
def LossLE (k : ℕ) : Prop :=
  ∀ θ o, (env n).totalValue θ o ≤ (env n).totalValue θ (D.outcome θ) + (k : ℝ)

/-- The welfare test at an arbitrary profile, in grid units. -/
theorem loss_iff (k : ℕ) :
    LossLE D k ↔ ∀ θ, if D.outcome θ then (θ false).val ≤ (θ true).val + k
      else (θ true).val ≤ (θ false).val + k := by
  constructor
  · intro h θ
    have a := h θ true
    have b := h θ false
    cases e : D.outcome θ <;>
      simp only [totalValue_eq, e, Bool.false_eq_true, ↓reduceIte] at a b ⊢ <;>
      apply (Nat.cast_le (α := ℝ)).mp <;> rw [Nat.cast_add] <;> linarith
  · intro h θ o
    specialize h θ
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    cases e : D.outcome θ <;>
      simp only [totalValue_eq, e, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      have h' := (Nat.cast_le (α := ℝ)).mpr h <;>
      rw [Nat.cast_add] at h' <;> split <;> linarith

/-- Feasibility with a budget restriction on the original message mechanism. -/
def Feasible (n m k : ℕ) (budget : MathEconLib.Mechanism Bool (Grid m) Bool → Prop) : Prop :=
  ∃ (P : MathEconLib.Mechanism Bool (Grid m) Bool) (τ : ∀ i, Grid n i → Grid m i),
    P.IsDSICWith (pref n) τ ∧ DirectMechanism.IsExPostIR (env n) (P.comap τ) ∧
    budget P ∧ LossLE (P.comap τ) k

/-- Two disjoint mandatory trade intervals cannot both contain the dominating price. -/
theorem capacity {k : ℕ} (h : Feasible n m k (·.IsNoDeficit)) : n ≤ 2 * k + 3 := by
  obtain ⟨P, τ, ic, ir, nd, loss⟩ := h
  obtain ⟨p, _, _, _, better⟩ := dominated P τ ic ir nd
  let Q := (posted 2 p).comap (accept n (by decide : 0 < 2) p)
  have qloss : LossLE Q k :=
    fun θ o ↦ (loss θ o).trans (add_le_add_left (better θ) _)
  have force (b s : Fin n) (gap : s.val + k < b.val) : s.val ≤ p ∧ p ≤ b.val := by
    have hl := (loss_iff Q k).mp qloss (pair b s)
    split at hl
    · exact ((posted_trade (by decide : 0 < 2) p (pair b s)).mp (by assumption)).2
    · change b.val ≤ s.val + k at hl
      omega
  by_contra bad
  have low := force ⟨k + 1, by omega⟩ ⟨0, by omega⟩ (by simp)
  have high := force ⟨2 * k + 3, by omega⟩ ⟨k + 2, by omega⟩ (by simp; omega)
  have hp : p ≤ k + 1 := low.2
  have hq : k + 2 ≤ p := high.1
  omega

/-- With one message the two extreme profiles induce the same outcome. -/
theorem one_bound {k : ℕ} (h : Feasible n 1 k (·.IsNoDeficit)) : n ≤ k + 1 := by
  obtain ⟨P, τ, _, _, _, loss⟩ := h
  by_contra bad
  let lo : Fin n := ⟨0, by omega⟩
  let hi : Fin n := ⟨k + 1, by omega⟩
  have a := (loss_iff _ _).mp loss (pair lo hi)
  have b := (loss_iff _ _).mp loss (pair hi lo)
  have e : (P.comap τ).outcome (pair lo hi) = (P.comap τ).outcome (pair hi lo) := by
    apply congrArg P.outcome
    exact Subsingleton.elim _ _
  rw [e] at a
  split at a
  · change k + 1 ≤ 0 + k at a
    omega
  · rw [ite_eq_right (by assumption)] at b
    change k + 1 ≤ 0 + k at b
    omega

/-- Minimum worst-case loss in ticks, with natural subtraction. -/
def optimum (n m : ℕ) := if m = 1 then n - 1 else (n - 2) / 2

/-- One price attains the lower bound while returning all payments to the seller. -/
theorem attain {k : ℕ} (hm : 0 < m) (h : optimum n m ≤ k) :
    Feasible n m k (·.IsBudgetBalanced) := by
  refine ⟨posted m (k + 1), accept n hm (k + 1), posted_dsic _ _ _, posted_ir _ _ _,
    posted_balanced _ _, (loss_iff _ _).mpr ?_⟩
  intro θ
  simp only [posted_trade]
  unfold optimum at h
  split at h <;> split <;> omega

/-- Exact welfare frontier for weak and strong budget balance on the same grid. -/
theorem frontier (n m k : ℕ) (hm : 0 < m) :
    (Feasible n m k (·.IsNoDeficit) ↔ optimum n m ≤ k) ∧
    (Feasible n m k (·.IsBudgetBalanced) ↔ optimum n m ≤ k) := by
  have lower : Feasible n m k (·.IsNoDeficit) → optimum n m ≤ k := by
    intro h
    unfold optimum
    split
    · subst m
      have := one_bound h
      omega
    · have := capacity h
      omega
  have weaken : Feasible n m k (·.IsBudgetBalanced) → Feasible n m k (·.IsNoDeficit) := by
    rintro ⟨P, τ, ic, ir, bb, hl⟩
    exact ⟨P, τ, ic, ir, bb.isNoDeficit, hl⟩
  exact ⟨⟨lower, fun h ↦ weaken (attain hm h)⟩, ⟨fun h ↦ lower (weaken h), attain hm⟩⟩

end MathEconLib.Mechanism.BilateralTrade

end
