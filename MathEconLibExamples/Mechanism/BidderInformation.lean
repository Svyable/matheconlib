/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Mechanism.SecondPricePivot
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact redistribution from bidder information in a second-price auction

Bidder zero has a finite prior over nonnegative private values. Bidder one's
value and bid are the same fixed known amount. A risk-neutral uninformed
bidder zero optimally reports the prior mean; with full revelation, reporting
the realized value is optimal. The two policies yield an exact transfer
from seller revenue to each bidder and an equally large total surplus gain.

The result concerns these policies for this fixed auction, not all equilibrium
selections, variable/correlated rival bids, reserve choices, or revenue rankings
under arbitrary information structures. It uses Arthur Freitas Ramos's native
SecondPricePivot example, Vickrey (1961) and the perfect-information comparison
of Blackwell (1953). No novelty claim.
-/

@[expose] public noncomputable section

open BigOperators MathEconLib.Probability MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open scoped NNReal

namespace MathEconLib.Examples.Mechanism.BidderInformation

open SecondPricePivot

/-- Bidder zero's value or report followed by the fixed rival bid. -/
def pair (x b : ℝ≥0) : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then x else b

/-- The native seller receipt is the smaller report, including a tie. -/
theorem native_revenue (t b : ℝ≥0) :
    auction.revenue (pair t b) = min (t : ℝ) (b : ℝ) := by
  rw [revenue_eq_sum_payment, Fin.sum_univ_two, SecondPricePivot.payment, SecondPricePivot.payment]
  by_cases h : b ≤ t
  · have hr : (b : ℝ) ≤ t := h
    simp [winner, other, pair, h, min_eq_right hr]
  · have hr : (t : ℝ) ≤ b := (le_of_not_ge h)
    simp [winner, other, pair, h, min_eq_left hr]

/-- Actual utility uses the true value x, not the bidder's report t. -/
theorem native_buyer_zero (x t b : ℝ≥0) :
    environment.utility auction 0 (pair x b) (pair t b) =
      if b ≤ t then (x : ℝ) - b else 0 := by
  rw [QuasilinearEnvironment.utility_eq_value_sub_payment]
  change environment.value 0 (pair x b) (winner (pair t b)) -
    auction.payment 0 (pair t b) = _
  rw [SecondPricePivot.payment]
  by_cases h : b ≤ t <;> simp [environment, winner, other, pair, h]

/-- The rival's utility depends on the first bidder's report and the
rival's fixed true value; the rival's value is reported truthfully. -/
theorem native_buyer_one (x t b : ℝ≥0) :
    environment.utility auction 1 (pair x b) (pair t b) =
      max 0 ((b : ℝ) - t) := by
  rw [QuasilinearEnvironment.utility_eq_value_sub_payment]
  change environment.value 1 (pair x b) (winner (pair t b)) -
    auction.payment 1 (pair t b) = _
  rw [SecondPricePivot.payment]
  by_cases h : b ≤ t
  · have hr : (b : ℝ) ≤ t := h
    simp [environment, winner, other, pair, h, max_eq_left (sub_nonpos.mpr hr)]
  · have hr : (t : ℝ) ≤ b := le_of_not_ge h
    simp [environment, winner, other, pair, h, max_eq_right (sub_nonneg.mpr hr)]

variable {Ω : Type*} [Fintype Ω]

/-- The nonnegative expected private value is a feasible native report. -/
def meanBid (d : FinDist Ω) (X : Ω → ℝ≥0) : ℝ≥0 :=
  ⟨d.expect (fun ω ↦ (X ω : ℝ)), d.expect_nonneg _ (fun ω ↦ (X ω).property)⟩

/-- Expected seller receipts of a state-dependent reporting policy. -/
def sellerValue (d : FinDist Ω) (b : ℝ≥0) (r : Ω → ℝ≥0) : ℝ :=
  d.expect (fun ω ↦ auction.revenue (pair (r ω) b))

/-- Expected actual utility of either bidder. -/
def buyerValue (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0)
    (r : Ω → ℝ≥0) (i : Fin 2) : ℝ :=
  d.expect (fun ω ↦ environment.utility auction i (pair (X ω) b) (pair (r ω) b))

/-- Welfare values the actual allocation at the true types, not at reports. -/
def welfare (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0) (r : Ω → ℝ≥0) : ℝ :=
  d.expect (fun ω ↦ environment.totalValue (pair (X ω) b) (auction.outcome (pair (r ω) b)))

/-- The expected utility of any uninformed report equals the native utility
of a bidder whose true value is the prior mean. The rival's bid is fixed. -/
theorem constant_bid_utility (d : FinDist Ω) (X : Ω → ℝ≥0) (b t : ℝ≥0) :
    buyerValue d X b (fun _ ↦ t) 0 =
      environment.utility auction 0 (pair (meanBid d X) b) (pair t b) := by
  unfold buyerValue
  simp_rw [native_buyer_zero]
  by_cases h : b ≤ t
  · simp only [h, ite_true, FinDist.expect_sub, FinDist.expect_const]
    rfl
  · simp [h, FinDist.expect_const]

/-- The native DSIC theorem applies to the mean type and proves optimality
against every constant report; there is no finite report-menu assumption. -/
theorem mean_bid_optimal (d : FinDist Ω) (X : Ω → ℝ≥0) (b t : ℝ≥0) :
    buyerValue d X b (fun _ ↦ t) 0 ≤ buyerValue d X b (fun _ ↦ meanBid d X) 0 := by
  rw [constant_bid_utility, constant_bid_utility]
  have h := SecondPricePivot.isDSIC 0 (pair (meanBid d X) b) (pair t b)
  have he : Function.update (pair t b) 0 (pair (meanBid d X) b 0) =
      pair (meanBid d X) b := by
    funext i
    fin_cases i <;> simp [pair]
  rw [he] at h
  exact h

/-- Perfect revelation makes the actual true report optimal among arbitrary
state-contingent own reports, with the rival bid still fixed. -/
theorem revealed_bid_optimal (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0)
    (r : Ω → ℝ≥0) : buyerValue d X b r 0 ≤ buyerValue d X b X 0 := by
  unfold buyerValue
  apply d.expect_mono
  intro ω
  have h := SecondPricePivot.isDSIC 0 (pair (X ω) b) (pair (r ω) b)
  have he : Function.update (pair (r ω) b) 0 (pair (X ω) b 0) = pair (X ω) b := by
    funext i
    fin_cases i <;> simp [pair]
  rw [he] at h
  exact h

/-- The welfare accounting identity holds for arbitrary supplied reports. -/
theorem welfare_eq_accounts (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0)
    (r : Ω → ℝ≥0) :
    welfare d X b r = buyerValue d X b r 0 + buyerValue d X b r 1 + sellerValue d b r := by
  unfold welfare buyerValue sellerValue
  rw [← FinDist.expect_add, ← FinDist.expect_add]
  apply congrArg (d.expect : (Ω → ℝ) → ℝ)
  funext ω
  change environment.totalValue (pair (X ω) b) (auction.outcome (pair (r ω) b)) =
    environment.utility auction 0 (pair (X ω) b) (pair (r ω) b) +
      environment.utility auction 1 (pair (X ω) b) (pair (r ω) b) +
      auction.revenue (pair (r ω) b)
  rw [QuasilinearEnvironment.utility_eq_value_sub_payment,
    QuasilinearEnvironment.utility_eq_value_sub_payment, revenue_eq_sum_payment,
    QuasilinearEnvironment.totalValue, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Expected positive and negative deviations around the fixed rival value
measure the common welfare gain (the smaller of the two tail expectations). -/
def disclosureGain (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0) : ℝ :=
  min (d.expect (fun ω ↦ max 0 ((X ω : ℝ) - b)))
    (d.expect (fun ω ↦ max 0 ((b : ℝ) - X ω)))

private theorem positive_negative_balance (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0) :
    d.expect (fun ω ↦ max 0 ((X ω : ℝ) - b)) -
      d.expect (fun ω ↦ max 0 ((b : ℝ) - X ω)) = (meanBid d X : ℝ) - b := by
  rw [← FinDist.expect_sub]
  have h : (fun ω ↦ max 0 ((X ω : ℝ) - b) - max 0 ((b : ℝ) - X ω)) =
      (fun ω ↦ (X ω : ℝ) - b) := by
    funext ω
    rcases le_total (X ω : ℝ) b with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), sub_zero]
  rw [h, FinDist.expect_sub, FinDist.expect_const]
  rfl

private theorem true_buyer_zero (x b : ℝ≥0) :
    environment.utility auction 0 (pair x b) (pair x b) = max 0 ((x : ℝ) - b) := by
  rw [native_buyer_zero]
  by_cases h : b ≤ x
  · have hr : (b : ℝ) ≤ x := h
    rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr hr)]
  · have hr : (x : ℝ) ≤ b := le_of_not_ge h
    rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr hr)]

private theorem min_eq_value_sub_gain (x b : ℝ) : min x b = x - max 0 (x - b) := by
  rcases le_total x b with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

/-- Full revelation reduces seller revenue by exactly the gain to each
bidder. Total expected true welfare increases by that same amount. -/
theorem disclosure_accounting (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0) :
    let m := meanBid d X
    let D := disclosureGain d X b
    sellerValue d b (fun _ ↦ m) - sellerValue d b X = D ∧
      buyerValue d X b X 0 - buyerValue d X b (fun _ ↦ m) 0 = D ∧
      buyerValue d X b X 1 - buyerValue d X b (fun _ ↦ m) 1 = D ∧
      welfare d X b X - welfare d X b (fun _ ↦ m) = D := by
  dsimp only
  let p := d.expect (fun ω ↦ max 0 ((X ω : ℝ) - b))
  let n := d.expect (fun ω ↦ max 0 ((b : ℝ) - X ω))
  let m := meanBid d X
  have hbal : p - n = (m : ℝ) - b := positive_negative_balance d X b
  have hp : p - max 0 ((m : ℝ) - b) = min p n := by
    rw [← hbal]
    exact (min_eq_value_sub_gain p n).symm
  have hn : n - max 0 ((b : ℝ) - m) = min p n := by
    have h : (b : ℝ) - m = n - p := by linarith
    rw [h, ← min_eq_value_sub_gain, min_comm]
  have hf₀ : buyerValue d X b X 0 = p := by
    unfold buyerValue p
    simp_rw [true_buyer_zero]
  have hc₀ : buyerValue d X b (fun _ ↦ m) 0 = max 0 ((m : ℝ) - b) := by
    rw [constant_bid_utility, true_buyer_zero]
  have hf₁ : buyerValue d X b X 1 = n := by
    unfold buyerValue n
    simp_rw [native_buyer_one]
  have hc₁ : buyerValue d X b (fun _ ↦ m) 1 = max 0 ((b : ℝ) - m) := by
    unfold buyerValue
    simp_rw [native_buyer_one]
    exact d.expect_const _
  have hsf : sellerValue d b X = (m : ℝ) - p := by
    unfold sellerValue
    simp_rw [native_revenue, min_eq_value_sub_gain]
    rw [FinDist.expect_sub]
    rfl
  have hsc : sellerValue d b (fun _ ↦ m) = (m : ℝ) - max 0 ((m : ℝ) - b) := by
    unfold sellerValue
    simp_rw [native_revenue, min_eq_value_sub_gain]
    exact d.expect_const _
  change sellerValue d b (fun _ ↦ m) - sellerValue d b X = min p n ∧
    buyerValue d X b X 0 - buyerValue d X b (fun _ ↦ m) 0 = min p n ∧
    buyerValue d X b X 1 - buyerValue d X b (fun _ ↦ m) 1 = min p n ∧
    welfare d X b X - welfare d X b (fun _ ↦ m) = min p n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsc, hsf]
    linarith
  · rw [hf₀, hc₀, hp]
  · rw [hf₁, hc₁, hn]
  · rw [welfare_eq_accounts, welfare_eq_accounts, hf₀, hf₁, hc₀, hc₁, hsc, hsf]
    linarith

private theorem expect_pos_iff_live (d : FinDist Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    0 < d.expect f ↔ ∃ ω, 0 < d.pmf ω ∧ 0 < f ω := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ ω, d.pmf ω * f ω) = 0 := by
      apply Finset.sum_eq_zero
      intro ω _
      rcases (d.nonneg ω).eq_or_lt with hp | hp
      · rw [← hp, zero_mul]
      · rw [le_antisymm (hn ω hp) (hf ω), mul_zero]
    rw [hz] at h
    exact (lt_irrefl _ h)
  · rintro ⟨ω, hp, hv⟩
    exact (mul_pos hp hv).trans_le (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (d.nonneg k) (hf k)) (Finset.mem_univ ω))

/-- A strict gain needs positive prior mass strictly above and below the
rival's value. Null states and exact ties cannot create that gain. -/
theorem disclosureGain_pos_iff (d : FinDist Ω) (X : Ω → ℝ≥0) (b : ℝ≥0) :
    0 < disclosureGain d X b ↔
      (∃ ω, 0 < d.pmf ω ∧ b < X ω) ∧
      (∃ ω, 0 < d.pmf ω ∧ X ω < b) := by
  unfold disclosureGain
  rw [lt_min_iff, expect_pos_iff_live d _ (fun _ ↦ le_max_left _ _),
    expect_pos_iff_live d _ (fun _ ↦ le_max_left _ _)]
  simp only [lt_max_iff, lt_irrefl, false_or, sub_pos, NNReal.coe_lt_coe]

end MathEconLib.Examples.Mechanism.BidderInformation
