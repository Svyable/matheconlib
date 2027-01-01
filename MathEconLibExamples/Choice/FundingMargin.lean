/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.AssetClearing
import Mathlib.Tactic.Linarith

/-!
# Financing a fixed commitment after a cash shock

Value payments by their leakage to outside claimants. A commitment backed by this
value remains covered if the initial margin absorbs all weighted cash losses.
No ordering between the two cash vectors is required.
-/

public section
namespace MathEconLib.Examples.Choice.InterbankClearing

open Finset

/-- A sufficient funding margin uniform over every stressed clearing selection. -/
theorem funding_margin {I : Type*} [Fintype I]
    (k : I → I → ℝ) (face floor a b w : I → ℝ)
    (hk : ∀ j i, 0 ≤ k j i) (hw : ∀ i, 0 ≤ w i)
    (leak : ∀ j, (∑ i, w i * k j i) ≤ w j)
    {p q : I → ℝ} (hp : clears k face a floor p) (hq : clears k face b floor q)
    {cost margin : ℝ} (loss : (∑ i, w i * excess b a i) ≤ margin)
    (funded : cost + margin ≤ ∑ j, (w j - ∑ i, w i * k j i) * p j) :
    cost ≤ ∑ j, (w j - ∑ i, w i * k j i) * q j := by
  have h := (outside_shock k face floor b a w hk hw hq hp).trans loss
  have drop : (∑ j, (w j - ∑ i, w i * k j i) * p j) -
      (∑ j, (w j - ∑ i, w i * k j i) * q j) ≤ margin := by
    rw [← sum_sub_distrib]
    refine le_trans (sum_le_sum fun j _ => ?_) h
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr (leak j))
  linarith only [funded, drop]

end MathEconLib.Examples.Choice.InterbankClearing
