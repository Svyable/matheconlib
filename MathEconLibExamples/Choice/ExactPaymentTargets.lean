/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.AssetClearing
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Inverting a bank–asset settlement with nonnegative cash injections

A regulator specifies exact payments in one fixed numeraire and can add cash at
any node. A transfer that would push a creditor above its requested interior
payment can make the entire target impossible. At face value the payment cap
absorbs excess receipts. At the floor no cash need be spent.

The least feasible injection is coordinatewise, so it also works under any
monotone budget. Strict leakage makes the requested outcome unique.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

variable {B A : Type*} [Fintype B] [Fintype A]
  (w : B × A → B × A → ℝ) (face cash floor q : B × A → ℝ)

/-- Existing receipts at the proposed vector must not force a higher payment,
except when the face cap binds. -/
def ExactTarget : Prop :=
  ∀ i, floor i ≤ q i ∧ q i ≤ face i ∧
    (q i < face i → cash i + receipts w q i ≤ q i)

/-- External finance needed at this vector, net of incoming payments and
any guarantee. Cash and payments are expressed in the same value units. -/
def targetFunding (i : B × A) : ℝ :=
  if floor i < q i then max 0 (q i - (cash i + receipts w q i)) else 0

/-- Every successful plan covers this vector component by component.
No assumption on the conversion weights is needed in this direction. -/
theorem exact_target_necessary (hfloor : ∀ i, floor i ≤ face i)
    {u : B × A → ℝ} (hu : ∀ i, 0 ≤ u i)
    (h : clears w face (cash + u) floor q) :
    ExactTarget w face cash floor q ∧ targetFunding w cash floor q ≤ u := by
  have stepEq (i : B × A) :
      min (face i) (max (floor i) (cash i + u i + receipts w q i)) = q i :=
    congrFun h.2 i
  constructor
  · intro i
    have := stepEq i
    have := hu i
    have := hfloor i
    grind
  · intro i
    have := stepEq i
    have := hu i
    unfold targetFunding
    split <;> grind

/-- The gap payment realizes any consistent target, even if the network
permits multiple settlements. -/
theorem exact_target_sufficient (hg : ∀ i, 0 ≤ floor i)
    (h : ExactTarget w face cash floor q) :
    (∀ i, 0 ≤ targetFunding w cash floor q i) ∧
    clears w face (cash + targetFunding w cash floor q) floor q := by
  refine ⟨fun i => ?_, fun i => ⟨(hg i).trans (h i).1, (h i).2.1⟩, funext fun i => ?_⟩
  · unfold targetFunding
    split
    · exact le_max_left _ _
    · exact le_rfl
  · obtain ⟨hl, hu, hc⟩ := h i
    simp only [step, Pi.add_apply, targetFunding]
    split <;> grind

/-- Exact inverse problem with a hard appropriation. The same plan must
realize q and rule out any other clearing outcome. -/
theorem exact_target_budget_iff (hw : ∀ i j, 0 ≤ w i j)
    (out : ∀ i, ∑ j, w i j < 1) (hg : ∀ i, 0 ≤ floor i)
    (hfloor : ∀ i, floor i ≤ face i) (budget : ℝ) :
    (∃ u : B × A → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ budget ∧
      clears w face (cash + u) floor q ∧
      ∀ p, clears w face (cash + u) floor p → p = q) ↔
    ExactTarget w face cash floor q ∧
      (∑ i, targetFunding w cash floor q i) ≤ budget := by
  constructor
  · rintro ⟨u, hu, hb, hq, _⟩
    obtain ⟨ht, hle⟩ := exact_target_necessary w face cash floor q hfloor hu hq
    exact ⟨ht, (Finset.sum_le_sum fun i _ => hle i).trans hb⟩
  · rintro ⟨ht, hb⟩
    obtain ⟨hn, hq⟩ := exact_target_sufficient w face cash floor q hg ht
    obtain ⟨r, _, hr⟩ := asset_settlement w face floor
      (cash + targetFunding w cash floor q) hw out (fun i => (hg i).trans (hfloor i)) hg
    exact ⟨_, hn, hb, hq, fun p hp => (hr p hp).trans (hr q hq).symm⟩

/-- The minimum appropriation covers the externally weighted positive
payment changes from every baseline clearing, even without strict leakage. -/
theorem exact_target_outside_bound (hw : ∀ i j, 0 ≤ w i j)
    (hg : ∀ i, 0 ≤ floor i) (h : ExactTarget w face cash floor q)
    {p : B × A → ℝ} (hp : clears w face cash floor p) :
    (∑ i, (1 - ∑ j, w i j) * excess p q i) ≤ ∑ i, targetFunding w cash floor q i := by
  obtain ⟨hn, hq⟩ := exact_target_sufficient w face cash floor q hg h
  refine (asset_injection_bound w face floor cash _ p q hw hp hq).trans ?_
  apply Finset.sum_le_sum
  intro i _
  change max 0 (cash i + targetFunding w cash floor q i - cash i) ≤ _
  rw [add_sub_cancel_left, max_eq_right (hn i)]

/-- Paying two at one bank forces at least one at a creditor in another
asset. Requesting zero there is impossible. Requesting one costs two. -/
theorem cross_asset_target_test :
    let k := fun j i : Bool × Bool =>
      if j = (false, false) ∧ i = (true, true) then (1 : ℝ) / 2 else 0
    let d := fun _ : Bool × Bool => (2 : ℝ)
    let target := fun (t : ℝ) (i : Bool × Bool) =>
      if i = (false, false) then 2 else if i = (true, true) then t else 0
    ¬ ExactTarget k d 0 0 (target 0) ∧ ExactTarget k d 0 0 (target 1) ∧
      (∑ i, targetFunding k 0 0 (target 1) i) = 2 := by
  intro k d target
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hbad := (h (true, true)).2.2
    norm_num [receipts, Fintype.sum_prod_type, k, d, target] at hbad
  · rintro ⟨i, j⟩
    cases i <;> cases j <;> norm_num [receipts, Fintype.sum_prod_type, k, d, target]
  · norm_num [Fintype.sum_prod_type, targetFunding, receipts, k, target, max_def]

end MathEconLib.Examples.Choice.InterbankClearing
