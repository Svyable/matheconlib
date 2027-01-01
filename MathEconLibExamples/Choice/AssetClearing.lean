/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public import MathEconLibExamples.Choice.InterbankClearing
import Mathlib.Tactic.Ring

/-!
# Cross-asset clearing and outside-value sensitivity

Index obligations by bank and settlement asset. Entry k j i is the quantity
of asset at i delivered per unit paid at j, after fixed conversion. The
prices w are positive accounting weights, with no endogenous price feedback.
An increase in payments consumes outside value, even with payment floors.
-/
@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing
open Finset
variable {I : Type*} [Fintype I]

/-- One-sided stability for any two clearing selections, even if nonunique. -/
theorem outside_shock (k : I → I → ℝ) (face floor a b w : I → ℝ)
    (hk : ∀ j i, 0 ≤ k j i) (hw : ∀ i, 0 ≤ w i)
    {p q : I → ℝ} (hp : clears k face a floor p) (hq : clears k face b floor q) :
    (∑ j, (w j - ∑ i, w i * k j i) * excess p q j) ≤
      ∑ i, w i * excess a b i := by
  have localBound (i : I) :
      excess p q i ≤ excess a b i + receipts k (excess p q) i := by
    have h₁ := congrFun hp.2 i
    have h₂ := congrFun hq.2 i
    have h₃ := receipts_change k hk p q i
    have hz : 0 ≤ receipts k (excess p q) i :=
      sum_nonneg fun j _ => mul_nonneg (hk j i) (le_max_left _ _)
    unfold step at h₁ h₂
    change max 0 (q i - p i) ≤ max 0 (b i - a i) + receipts k (excess p q) i
    grind
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (localBound i) (hw i)
  have swap : (∑ i, w i * receipts k (excess p q) i) =
      ∑ j, (∑ i, w i * k j i) * excess p q j := by
    simp only [receipts, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  simp only [mul_add, sum_add_distrib] at h
  rw [swap] at h
  simp only [sub_mul, sum_sub_distrib]
  exact sub_le_iff_le_add.mpr h

/-- Positive external value loss at every bank-asset pair suffices for unique
settlement. Raw row sums may exceed one when the recipient asset is cheaper. -/
theorem asset_clearing {Bank Asset : Type*} [Fintype Bank] [Fintype Asset]
    (k : Bank × Asset → Bank × Asset → ℝ) (face cash floor : Bank × Asset → ℝ)
    (price : Asset → ℝ) (hk : ∀ j i, 0 ≤ k j i) (hw : ∀ x, 0 < price x)
    (leak : ∀ j, (∑ i : Bank × Asset, price i.2 * k j i) < price j.2)
    (hf : ∀ i, 0 ≤ face i) (hg : ∀ i, 0 ≤ floor i) :
    ∃! p, clears k face cash floor p := by
  obtain ⟨l, u, hl, hu, bounds⟩ := extremal k face cash floor hk hf hg
  refine ⟨l, hl, fun p hp => le_antisymm ?_ (bounds p hp).1⟩
  have h := outside_shock k face floor cash cash (fun i => price i.2)
    hk (fun i => (hw i.2).le) hl hp
  have zero : ∀ i, excess cash cash i = 0 := by intro i; simp [excess]
  simp only [zero, mul_zero, sum_const_zero] at h
  have each := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (sub_nonneg.mpr (leak i).le)
      (show 0 ≤ excess l p i from le_max_left _ _))).mp
    (le_antisymm h (sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (leak i).le) (le_max_left _ _)))
  intro i
  have hi := (mul_eq_zero.mp (each i (mem_univ i))).resolve_left (sub_pos.mpr (leak i)).ne'
  exact sub_nonpos.mp ((le_max_right _ _).trans hi.le)
end MathEconLib.Examples.Choice.InterbankClearing
