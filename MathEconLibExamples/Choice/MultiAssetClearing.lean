/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.InterbankClearing
import Mathlib.Tactic.Ring

/-!
# Clearing with common asset exposures and endogenous prices

A bank's liquid resources include its portfolio at the clearing quotes. Each quote
is affine in the payment vector. Lower repayments depress quotes when price impacts
are nonnegative. These coefficients are supplied by the model. There is no
liquidation optimization, transaction cost, or separate conservation law for trades.

The proportional payment leg uses the Eisenberg and Noe (2001) example in
`InterbankClearing`, https://doi.org/10.1287/mnsc.47.2.236.9835. The affinity
assumption lets us reuse its fixed points exactly. Effective coefficients measure
feedback, so their row sums may exceed one even for a legal liability network.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.MultiAssetClearing

open InterbankClearing

variable {I A : Type*} [Fintype I] [Fintype A]
variable (share : I → I → ℝ) (face cash floor : I → ℝ)
variable (hold impact : I → A → ℝ) (base : A → ℝ)

/-- The payment of bank j moves quote a by `impact j a` per unit. -/
def quote (p : I → ℝ) (a : A) := base a + ∑ j, impact j a * p j

/-- Cash plus the value of the portfolio, before interbank receipts. -/
def marked (q : A → ℝ) (i : I) := cash i + ∑ a, hold i a * q a

/-- The two equations are simultaneous. A price vector alone does not clear debt. -/
def joint (p : I → ℝ) (q : A → ℝ) : Prop :=
  q = quote impact base p ∧ clears share face (marked cash hold q) floor p

/-- Effective payment feedback from j to i via direct claims and common assets. -/
def link (j i : I) := share j i + ∑ a, impact j a * hold i a

/-- The system-wide gain from one extra unit of repayment at j. -/
def gain (j : I) := (∑ i, share j i) + ∑ a, impact j a * ∑ i, hold i a

/-- It suffices to check direct row sums and aggregate positions in each asset. -/
theorem sum_link (j : I) : ∑ i, link share hold impact j i = gain share hold impact j := by
  unfold link gain
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Collecting the price effects by paying bank preserves each bank's resources. -/
theorem resources (p : I → ℝ) (i : I) :
    marked cash hold (quote impact base p) i + receipts share p i =
      marked cash hold base i + receipts (link share hold impact) p i := by
  have h : (∑ a, ∑ j, hold i a * (impact j a * p j)) =
      ∑ j, ∑ a, impact j a * hold i a * p j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  unfold marked quote receipts link
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [h]
  ring

/-- Exact reduction, without any sign, small-feedback or uniqueness assumptions. -/
theorem joint_iff (p : I → ℝ) (q : A → ℝ) :
    joint share face cash floor hold impact base p q ↔
      q = quote impact base p ∧
      clears (link share hold impact) face (marked cash hold base) floor p := by
  have ht : step share face (marked cash hold (quote impact base p)) floor p =
      step (link share hold impact) face (marked cash hold base) floor p := by
    funext i
    unfold step
    rw [resources]
  unfold joint
  constructor
  · rintro ⟨rfl, hb, he⟩
    exact ⟨rfl, hb, ht.symm.trans he⟩
  · rintro ⟨rfl, hb, he⟩
    exact ⟨rfl, hb, ht.trans he⟩

omit [Fintype I] in
private theorem link_nonneg (hs : ∀ j i, 0 ≤ share j i) (hh : ∀ i a, 0 ≤ hold i a)
    (hd : ∀ j a, 0 ≤ impact j a) (j i : I) : 0 ≤ link share hold impact j i :=
  add_nonneg (hs j i) (Finset.sum_nonneg fun a _ => mul_nonneg (hd j a) (hh i a))

/-- Least and greatest joint outcomes exist even above the uniqueness threshold. -/
theorem joint_extrema (hs : ∀ j i, 0 ≤ share j i) (hh : ∀ i a, 0 ≤ hold i a)
    (hd : ∀ j a, 0 ≤ impact j a) (hf : ∀ i, 0 ≤ face i) (hg : ∀ i, 0 ≤ floor i) :
    ∃ l u q r, joint share face cash floor hold impact base l q ∧
      joint share face cash floor hold impact base u r ∧
      ∀ p s, joint share face cash floor hold impact base p s → l ≤ p ∧ p ≤ u ∧ q ≤ s ∧ s ≤ r := by
  have mono : Monotone (quote impact base) := by
    intro x y h a
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hd j a))
  obtain ⟨l, u, hl, hu, h⟩ := extremal (link share hold impact) face (marked cash hold base)
    floor (link_nonneg share hold impact hs hh hd) hf hg
  refine ⟨l, u, quote impact base l, quote impact base u,
    (joint_iff share face cash floor hold impact base _ _).mpr ⟨rfl, hl⟩,
    (joint_iff share face cash floor hold impact base _ _).mpr ⟨rfl, hu⟩, ?_⟩
  intro p s hp
  obtain ⟨rfl, hc⟩ := (joint_iff share face cash floor hold impact base _ _).mp hp
  obtain ⟨h₁, h₂⟩ := h p hc
  exact ⟨h₁, h₂, mono h₁, mono h₂⟩

/-- Subunit total gain makes both payments and prices unique. -/
theorem joint_unique (hs : ∀ j i, 0 ≤ share j i) (hh : ∀ i a, 0 ≤ hold i a)
    (hd : ∀ j a, 0 ≤ impact j a) (hgain : ∀ j, gain share hold impact j < 1)
    {p u : I → ℝ} {q r : A → ℝ} (hp : joint share face cash floor hold impact base p q)
    (hu : joint share face cash floor hold impact base u r) : p = u ∧ q = r := by
  obtain ⟨rfl, hc⟩ := (joint_iff share face cash floor hold impact base _ _).mp hp
  obtain ⟨rfl, ht⟩ := (joint_iff share face cash floor hold impact base _ _).mp hu
  have he := InterbankClearing.unique (link share hold impact) face (marked cash hold base)
    floor (link_nonneg share hold impact hs hh hd) (fun j => by rw [sum_link]; exact hgain j) hc ht
  exact ⟨he, congrArg (quote impact base) he⟩

/-- A cash and base-price comparison. A common lower bound δ on the leakage
gives a 1/δ bound on aggregate upward payment changes. Reversing the two
outcomes gives the corresponding loss bound. -/
theorem payment_sensitivity (hs : ∀ j i, 0 ≤ share j i) (hh : ∀ i a, 0 ≤ hold i a)
    (hd : ∀ j a, 0 ≤ impact j a) (δ : ℝ) (hgain : ∀ j, gain share hold impact j ≤ 1 - δ)
    {p u : I → ℝ} {q r : A → ℝ} {cash' : I → ℝ} {base' : A → ℝ}
    (hp : joint share face cash floor hold impact base p q)
    (hu : joint share face cash' floor hold impact base' u r) :
    δ * (∑ i, excess p u i) ≤ ∑ i, excess (marked cash hold base) (marked cash' hold base') i := by
  have hc := ((joint_iff share face cash floor hold impact base p q).mp hp).2
  have ht := ((joint_iff share face cash' floor hold impact base' u r).mp hu).2
  let w := link share hold impact
  let c := marked cash hold base
  let d := marked cash' hold base'
  have hw : ∀ j i, 0 ≤ w j i := link_nonneg share hold impact hs hh hd
  have bound (i : I) : excess p u i ≤ excess c d i + receipts w (excess p u) i := by
    have h₁ : min (face i) (max (floor i) (c i + receipts w p i)) = p i := congrFun hc.2 i
    have h₂ : min (face i) (max (floor i) (d i + receipts w u i)) = u i := congrFun ht.2 i
    have h₃ := receipts_change w hw p u i
    have hz : 0 ≤ receipts w (excess p u) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j i) (le_max_left _ _)
    change max 0 (u i - p i) ≤ max 0 (d i - c i) + receipts w (excess p u) i
    grind
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  rw [Finset.sum_add_distrib, total_receipts] at hsum
  have grow : (∑ j, (∑ i, w j i) * excess p u j) ≤ (1 - δ) * ∑ j, excess p u j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right ((sum_link share hold impact j).le.trans (hgain j))
      (le_max_left _ _)
  change δ * (∑ i, excess p u i) ≤ ∑ i, excess c d i
  linarith only [hsum, grow]

/-! ## A two-bank, two-asset stress test with no direct interbank claims

Each bank holds one unit of each asset. Each bank moves just its own asset's
price. Both banks owe one unit to outsiders. The combined feedback can still
create a continuum of outcomes.
-/

/-- The gain is ρ, split equally across the two holders of each asset. -/
def diagonal (ρ : ℝ) (j a : Bool) := if j = a then ρ / 2 else 0

theorem diagonal_gain (ρ : ℝ) (j : Bool) :
    gain 0 (fun _ _ => 1) (diagonal ρ) j = ρ := by
  cases j <;> simp [gain, diagonal]

/-- Symmetric cash (1−ρ)t supports payments t at both banks. -/
theorem diagonal_joint (ρ t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    joint 0 (fun _ => 1) (fun _ => (1 - ρ) * t) 0 (fun _ _ => 1) (diagonal ρ) 0
      (fun _ => t) (fun _ => ρ * t / 2) := by
  refine ⟨funext fun a => ?_, fun _ => ht, funext fun i => ?_⟩
  · cases a <;> simp [quote, diagonal] <;> ring
  · have he : (1 - ρ) * t + 2 * (ρ * t / 2) = t := by ring
    simp [step, marked, receipts, he, max_eq_right ht.1, min_eq_right ht.2]

/-- At unit gain, every t in [0,1] clears with the very same zero cash and zero
base prices. No positive margin can be dropped from the uniform uniqueness test. -/
theorem critical_family (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    joint 0 (fun _ => 1) 0 0 (fun _ _ => 1) (diagonal 1) 0
      (fun _ => t) (fun _ => t / 2) := by
  simpa only [sub_self, zero_mul, one_mul] using! diagonal_joint 1 t ht

/-- For every positive margin δ ≤ 1, moving cash from zero to δ per bank
increases payments by one per bank. This attains the sensitivity bound. -/
theorem sharp_margin (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1) :
    (∀ j, gain 0 (fun _ _ => 1) (diagonal (1 - δ)) j = 1 - δ) ∧
    joint 0 (fun _ => 1) 0 0 (fun _ _ => 1) (diagonal (1 - δ)) 0 0 0 ∧
    joint 0 (fun _ => 1) (fun _ => δ) 0 (fun _ _ => 1) (diagonal (1 - δ)) 0
      (fun _ => 1) (fun _ => (1 - δ) / 2) ∧
    (∀ j a, 0 ≤ diagonal (1 - δ) j a) ∧
    δ * (∑ i : Bool, excess 0 (fun _ => 1) i) =
      ∑ i : Bool, excess 0 (fun _ => δ) i := by
  refine ⟨diagonal_gain _, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_zero, zero_div] using! diagonal_joint (1 - δ) 0 ⟨le_rfl, zero_le_one⟩
  · simpa using diagonal_joint (1 - δ) 1 ⟨zero_le_one, le_rfl⟩
  · intro j a
    unfold diagonal
    split
    · exact div_nonneg (sub_nonneg.mpr hu) (by norm_num)
    · exact le_rfl
  · simp [excess, max_eq_right hd.le, mul_comm]

end MathEconLib.Examples.Choice.MultiAssetClearing
