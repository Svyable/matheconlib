/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.AssetClearing

/-!
# Sharp gross-payment amplification under a cash shock

Use one coordinate for each bank and settlement asset. Both cash changes
and gross payment changes use fixed accounting weights. The response
certificate consists of one vector of continuation values and one
nonnegative flow for a unit shock at a maximizing coordinate.
The sharp comparison ranges over all books of face amounts and floors,
with the two scenarios using the same book. The attaining book need not
coincide with a particular institution's obligations.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

open Finset

variable {I : Type*} [Fintype I] (k : I → I → ℝ) (price : I → ℝ)

/-- Gross extra repayments divided by positive external cash changes are
bounded in value, including zero injections and nonunique clearings. -/
def BoundsAmplification (m : ℝ) : Prop :=
  ∀ face floor a b p q : I → ℝ,
    clears k face a floor p → clears k face b floor q →
      (∑ i, price i * excess p q i) ≤ m * ∑ i, price i * excess a b i

/-- A continuation value vector bounds the amplification of all cash shocks. -/
theorem boundsAmplification_of_values (v : I → ℝ) (m : ℝ)
    (hk : ∀ j i, 0 ≤ k j i) (hv : ∀ j, 0 ≤ v j)
    (balance : ∀ j, price j = v j - ∑ i, v i * k j i)
    (cap : ∀ j, v j ≤ m * price j) :
    BoundsAmplification k price m := by
  intro face floor a b p q hp hq
  calc
    _ = ∑ j, (v j - ∑ i, v i * k j i) * excess p q j :=
      sum_congr rfl fun j _ => congrArg (· * excess p q j) (balance j)
    _ ≤ ∑ i, v i * excess a b i := outside_shock k face floor a b v hk hv hp hq
    _ ≤ m * ∑ i, price i * excess a b i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cap i) (le_max_left _ _)

/-- A nonnegative unit response gives a matching lower bound. Set face
amounts equal to the response itself. Before the injection the all-zero
payment vector clears, and afterwards the response clears in full. -/
theorem BoundsAmplification.unit_bound [DecidableEq I] {m : ℝ}
    (hm : BoundsAmplification k price m) (t : I) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (response : ∀ i, z i = (if i = t then 1 else 0) + receipts k z i) :
    (∑ i, price i * z i) ≤ m * price t := by
  let e : I → ℝ := fun i => if i = t then 1 else 0
  have hp : clears k z 0 0 0 := by
    refine ⟨fun i => ⟨le_rfl, hz i⟩, funext fun i => ?_⟩
    simp [step, receipts, min_eq_right (hz i)]
  have hq : clears k z e 0 z := by
    refine ⟨fun i => ⟨hz i, le_rfl⟩, funext fun i => ?_⟩
    change min (z i) (max 0 ((if i = t then 1 else 0) + receipts k z i)) = z i
    rw [← response i, max_eq_right (hz i), min_self]
  have he : excess 0 e = e := by
    funext i
    have h : 0 ≤ e i := by unfold e; split <;> norm_num
    simp [excess, max_eq_right h]
  have hzero : excess 0 z = z := by
    funext i
    simp [excess, max_eq_right (hz i)]
  have h := hm z 0 0 e 0 z hp hq
  rw [hzero, he] at h
  simpa [e, mul_ite] using h

/-- Exact sharpness from one maximizing unit shock, without inverting a
matrix or requiring that each individual row has strict value leakage. -/
theorem least_amplification [DecidableEq I] (v : I → ℝ) (m : ℝ)
    (t : I) (z : I → ℝ) (hk : ∀ j i, 0 ≤ k j i) (hv : ∀ j, 0 ≤ v j)
    (balance : ∀ j, price j = v j - ∑ i, v i * k j i)
    (cap : ∀ j, v j ≤ m * price j) (tight : v t = m * price t)
    (ht : 0 < price t) (hz : ∀ i, 0 ≤ z i)
    (response : ∀ i, z i = (if i = t then 1 else 0) + receipts k z i) :
    IsLeast {c | BoundsAmplification k price c} m := by
  refine ⟨boundsAmplification_of_values k price v m hk hv balance cap, ?_⟩
  intro c hc
  have hflow : (∑ i, v i * receipts k z i) = ∑ j, (∑ i, v i * k j i) * z j := by
    simp only [receipts, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have heq : (∑ i, v i * z i) = v t + ∑ i, v i * receipts k z i := by
    calc
      _ = ∑ i, v i * ((if i = t then 1 else 0) + receipts k z i) :=
        sum_congr rfl fun i _ => congrArg (v i * ·) (response i)
      _ = _ := by simp [mul_add, sum_add_distrib, mul_ite]
  have hvalue : (∑ i, price i * z i) = v t := by
    calc
      _ = ∑ j, (v j - ∑ i, v i * k j i) * z j :=
        sum_congr rfl fun j _ => congrArg (· * z j) (balance j)
      _ = _ := by simp only [sub_mul, sum_sub_distrib]; rw [← hflow, heq, add_sub_cancel_right]
  have h := BoundsAmplification.unit_bound k price hc t z hz response
  rw [hvalue, tight] at h
  exact le_of_mul_le_mul_right h ht

/-- Two banks, two assets. One high-priced unit pays 3/2 low-priced units
to the other bank. A low-priced unit sends 1/3 in the opposite direction.
Inject one high-priced unit and the clearing book pays 2 high plus 3 low.
The cash value is 2, the increase in gross repayments is 7. -/
theorem cross_asset_multiplier :
    let k := fun j i : Bool × Bool =>
      if i = (!j.1, !j.2) then (if j.2 then (3 : ℝ) / 2 else 1 / 3) else 0
    let price := fun i : Bool × Bool => if i.2 then (2 : ℝ) else 1
    IsLeast {c | BoundsAmplification k price c} (7 / 2) := by
  intro k price
  let v := fun i : Bool × Bool => if i.2 then (7 : ℝ) else 10 / 3
  let z := fun i : Bool × Bool =>
    if i = (false, true) then (2 : ℝ) else if i = (true, false) then 3 else 0
  apply least_amplification k price v (7 / 2) (false, true) z
  · intro j i
    rcases j with ⟨b, a⟩
    cases a <;> simp only [k] <;> split <;> norm_num
  · rintro ⟨b, a⟩
    cases a <;> norm_num [v]
  · rintro ⟨b, a⟩
    cases b <;> cases a <;> norm_num [k, price, v, Fintype.sum_prod_type]
  · rintro ⟨b, a⟩
    cases a <;> norm_num [price, v]
  · norm_num [price, v]
  · norm_num [price]
  · rintro ⟨b, a⟩
    cases b <;> cases a <;> norm_num [z]
  · rintro ⟨b, a⟩
    cases b <;> cases a <;> norm_num [receipts, k, z, Fintype.sum_prod_type]

end MathEconLib.Examples.Choice.InterbankClearing
