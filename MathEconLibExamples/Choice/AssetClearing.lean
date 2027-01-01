/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.InterbankClearing
import Mathlib.Data.Fintype.Prod

/-!
# Multi-asset clearing under a cash shock

Each node is a bank and asset pair. All amounts use one fixed numeraire.
A row may route receipts across assets at fixed conversion weights.
There are no endogenous prices or liquidation sales.
-/

public section
namespace MathEconLib.Examples.Choice.InterbankClearing

variable {B A : Type*} [Fintype B] [Fintype A]
  (w : B × A → B × A → ℝ) (face floor : B × A → ℝ)

/-- Strict external shares give a unique simultaneous settlement. -/
theorem asset_settlement (cash : B × A → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (out : ∀ j, ∑ i, w j i < 1) (hf : ∀ i, 0 ≤ face i) (hg : ∀ i, 0 ≤ floor i) :
    ∃! p, clears w face cash floor p := by
  obtain ⟨p, _, hp, _, _⟩ := extremal w face cash floor hw hf hg
  exact ⟨p, hp, fun _ hq => unique w face cash floor hw out hq hp⟩

/-- External-share-weighted increases cannot exceed positive injections,
even for simultaneous withdrawals elsewhere. No strict leakage is needed. -/
theorem asset_injection_bound (cash next p q : B × A → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hp : clears w face cash floor p)
    (hq : clears w face next floor q) :
    ∑ i, (1 - ∑ j, w i j) * excess p q i ≤ ∑ i, excess cash next i := by
  have localBound (i : B × A) :
      excess p q i ≤ excess cash next i + receipts w (excess p q) i := by
    have a := congrFun hp.2 i
    have b := congrFun hq.2 i
    have c := receipts_change w hw p q i
    have d : 0 ≤ receipts w (excess p q) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j i) (le_max_left _ _)
    change max 0 (q i - p i) ≤ max 0 (next i - cash i) + receipts w (excess p q) i
    unfold step at a b
    grind
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => localBound i
  rw [Finset.sum_add_distrib, total_receipts] at h
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  linarith

end MathEconLib.Examples.Choice.InterbankClearing
