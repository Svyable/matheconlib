/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-!
# Inverse pricing on an indivisible investment menu

Plan i buys q i units and avoids a residual loss L i. Marginal savings per
unit decrease, but successive quantities may have arbitrary positive gaps.
Two comparisons recover the entire set of prices consistent with a choice,
even with different regret tolerances per unit for expansion and contraction.
The menu can start at a positive capacity and need not be bounded.
-/

public section

namespace MathEconLib.Investment

variable {L q : ℕ → ℝ}

/-- The break-even price for upgrading plan i to its successor. -/
noncomputable def cutoff (L q : ℕ → ℝ) (i : ℕ) : ℝ :=
  (L i - L (i + 1)) / (q (i + 1) - q i)

/-- At price p, no upgrade saves more than u per extra unit and no
downgrade saves more than d per unit removed. -/
def Consistent (L q : ℕ → ℝ) (n : ℕ) (p u d : ℝ) : Prop :=
  (∀ m, n ≤ m → L n + p * q n ≤ L m + p * q m + u * (q m - q n)) ∧
  (∀ m, m ≤ n → L n + p * q n ≤ L m + p * q m + d * (q n - q m))

/-- Sharp inverse demand bounds. Plan zero has no upper price restriction. -/
theorem consistent_iff (hq : StrictMono q) (h : Antitone (cutoff L q))
    (n : ℕ) (p u d : ℝ) :
    Consistent L q n p u d ↔
      cutoff L q n ≤ p + u ∧ (∀ i, i + 1 = n → p - d ≤ cutoff L q i) := by
  have gap (i : ℕ) : 0 < q (i + 1) - q i := sub_pos.mpr (hq (Nat.lt_succ_self i))
  constructor
  · rintro ⟨a, b⟩
    constructor
    · apply (div_le_iff₀ (gap n)).mpr
      linarith [a (n + 1) (Nat.le_succ n)]
    · rintro i rfl
      apply (le_div_iff₀ (gap i)).mpr
      linarith [b i (Nat.le_succ i)]
  · rintro ⟨a, b⟩
    constructor
    · intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        have step := (div_le_iff₀ (gap i)).mp ((h hi).trans a)
        linarith
    · intro m hm
      have step (i : ℕ) (hi : i < n) :
          L (i + 1) + p * q (i + 1) ≤ L i + p * q i + d * (q (i + 1) - q i) := by
        have hb := (b (n - 1) (by omega)).trans (h (show i ≤ n - 1 by omega))
        have := (le_div_iff₀ (gap i)).mp hb
        linarith
      suffices ∀ k, m ≤ k → k ≤ n →
          L k + p * q k ≤ L m + p * q m + d * (q k - q m) from this n hm le_rfl
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro hin
        linarith [ih (by omega), step i hin]

/-- With exact optimization, the adjacent break-even prices identify the
whole supporting interval, including its endpoints. -/
theorem optimal_iff (hq : StrictMono q) (h : Antitone (cutoff L q))
    (n : ℕ) (p : ℝ) :
    (∀ m, L n + p * q n ≤ L m + p * q m) ↔
      cutoff L q n ≤ p ∧ (∀ i, i + 1 = n → p ≤ cutoff L q i) := by
  have e := consistent_iff hq h n p 0 0
  simp only [Consistent, zero_mul, add_zero, sub_zero] at e
  rw [← e]
  exact ⟨fun H => ⟨fun m _ => H m, fun m _ => H m⟩,
    fun H m => (le_total n m).elim (H.1 m) (H.2 m)⟩

/-- Every plan is supported at its own upgrade price. In particular, the
lower endpoint is attainable even on an unbounded menu. -/
theorem optimal_at_cutoff (hq : StrictMono q) (h : Antitone (cutoff L q)) (n : ℕ) :
    ∀ m, L n + cutoff L q n * q n ≤ L m + cutoff L q n * q m := by
  apply (optimal_iff hq h n _).mpr
  exact ⟨le_rfl, fun i hi => h (show i ≤ n by omega)⟩

end MathEconLib.Investment
