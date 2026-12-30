/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Mechanism.BidderInformation
import Mathlib.Tactic.NormNum

/-!
Equiprobable values 0 and 4, rival value one. Without information bidder
zero reports two; with revelation, the actual value. The price of information
to the seller is 1/2, both bidders gain 1/2, and true welfare rises by 1/2.
-/

@[expose] public noncomputable section

open MathEconLib.Probability
open MathEconLib.Examples.Mechanism.BidderInformation
open scoped NNReal

namespace MathEconLibTest.BidderInformation

def values (ω : Bool) : ℝ≥0 := if ω then 4 else 0

theorem example_mean : meanBid FinDist.uniform values = 2 := by
  apply Subtype.ext
  change (FinDist.uniform : FinDist Bool).expect (fun ω ↦ (values ω : ℝ)) = 2
  norm_num [FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_apply, Fintype.sum_bool, values]

theorem example_gain : disclosureGain FinDist.uniform values 1 = 1/2 := by
  norm_num [disclosureGain, FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_apply,
    Fintype.sum_bool, values]

/-- All eight numerical accounts are from the native mechanism, not a
parallel hand-specified revenue model. -/
theorem example_accounts :
    sellerValue FinDist.uniform 1 (fun _ : Bool ↦ 2) = 1 ∧
    sellerValue FinDist.uniform 1 values = 1/2 ∧
    buyerValue FinDist.uniform values 1 (fun _ ↦ 2) 0 = 1 ∧
    buyerValue FinDist.uniform values 1 values 0 = 3/2 ∧
    buyerValue FinDist.uniform values 1 (fun _ ↦ 2) 1 = 0 ∧
    buyerValue FinDist.uniform values 1 values 1 = 1/2 ∧
    welfare FinDist.uniform values 1 (fun _ ↦ 2) = 2 ∧
    welfare FinDist.uniform values 1 values = 5/2 := by
  have hs : sellerValue FinDist.uniform 1 (fun _ : Bool ↦ 2) = 1 := by
    unfold sellerValue
    simp_rw [native_revenue]
    norm_num [FinDist.expect_const]
  have h₀ : buyerValue FinDist.uniform values 1 (fun _ ↦ 2) 0 = 1 := by
    rw [constant_bid_utility, native_buyer_zero, example_mean]
    norm_num
  have h₁ : buyerValue FinDist.uniform values 1 (fun _ ↦ 2) 1 = 0 := by
    unfold buyerValue
    simp_rw [native_buyer_one]
    norm_num [FinDist.expect_const]
  have hw : welfare FinDist.uniform values 1 (fun _ ↦ 2) = 2 := by
    rw [welfare_eq_accounts, h₀, h₁, hs]
    norm_num
  have h := disclosure_accounting FinDist.uniform values 1
  dsimp only at h
  rw [example_mean, example_gain, hs, h₀, h₁, hw] at h
  rcases h with ⟨hrev, hg₀, hg₁, hgain⟩
  exact ⟨hs, by linarith, h₀, by linarith, h₁, by linarith, hw, by linarith⟩

/-- An exact tie or an unsupported lower-value state contributes no
strict information gain. -/
theorem null_and_tie :
    disclosureGain (FinDist.pure true) values 4 = 0 ∧
      disclosureGain (FinDist.pure true) values 1 = 0 := by
  norm_num [disclosureGain, FinDist.expect_pure, values]

end MathEconLibTest.BidderInformation
