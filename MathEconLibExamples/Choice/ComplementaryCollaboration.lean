/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.ActivityPortfolio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Complementary collaboration and transferable surplus

The specialist-delivery linear program of `ActivityPortfolio.Delivery`
requires every selected specialty to beat the incumbent bundle. Here an
attained exact gain is distributed by voluntary, frictionless side payments.
A coordination fee is a real resource cost of activating the grand project.
The incumbent is always available. No proper coalition has a profitable
alternative in this particular complementary technology, not in general.

The construction works for arbitrary finite membership. It is an explicit
unanimity-type transferable-surplus example, not a universal claim about
collaboration or preferences.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ActivityPortfolio.Delivery

open Optimization.FiniteLP Finset

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- Actual feasible gains relative to the unit incumbent bill. -/
def deliveryGains (fee : F → ℝ) (s : Finset F) : Set ℝ :=
  {v | ∃ y, Feasible
    (expand (Matrix.of fun (_ : F) (_ : Unit) => (-1 : ℝ))
      (Matrix.of fun i j => if i = j then -1 else 0) s)
    (fun _ => -1) y ∧
    v = 1 + dotProduct (Sum.elim (fun _ : Unit => (-1 : ℝ)) (fun j : ↥s => -fee j.val)) y}

omit [Fintype F] in
/-- The gain set has a positive member exactly when the original specialist
portfolio saves money. -/
theorem exists_positive_gain_iff (fee : F → ℝ) (s : Finset F) :
    (∃ v ∈ deliveryGains fee s, 0 < v) ↔ Saves fee s := by
  unfold deliveryGains Saves Beats
  constructor
  · rintro ⟨v, ⟨y, hy, rfl⟩, hv⟩
    exact ⟨y, hy, by linarith only [hv]⟩
  · rintro ⟨y, hy, hv⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by linarith only [hv]⟩

/-- Every proper coalition of specialists has no positive delivery gain. -/
theorem proper_gain_nonpos (fee : F → ℝ) (hf : ∀ i, 0 ≤ fee i)
    {s : Finset F} (hs : s ≠ univ) {v : ℝ} (hv : v ∈ deliveryGains fee s) : v ≤ 0 := by
  by_contra! hp
  have h := (exists_positive_gain_iff fee s).mp ⟨v, hv, hp⟩
  exact hs ((saves_iff fee hf s).mp h).1

omit [DecidableEq F] in
private theorem sum_all_specialists (f : F → ℝ) :
    (∑ j : ↥(univ : Finset F), f j.val) = ∑ i, f i := by
  let e : ↥(univ : Finset F) ≃ F :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, mem_univ i⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- With every specialist present and total fee at most one, the specialist
plan supplies the full bundle and its fee vector is a dual upper certificate.
Thus the actual LP, not merely the strict-improvement predicate, attains this gain. -/
theorem grand_gain_optimal (fee : F → ℝ) (hf : ∀ i, 0 ≤ fee i)
    (hfee : ∑ i, fee i ≤ 1) :
    IsGreatest (deliveryGains fee univ) (1 - ∑ i, fee i) := by
  let A : Matrix F Unit ℝ := Matrix.of fun _ _ => -1
  let D : Matrix F F ℝ := Matrix.of fun i j => if i = j then -1 else 0
  let s : Finset F := univ
  let C : Unit ⊕ ↥s → ℝ := Sum.elim (fun _ => -1) (fun j => -fee j.val)
  let plan : Unit ⊕ ↥s → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hp : Feasible (expand A D s) (fun _ => -1) plan := by
    constructor
    · rintro (u | j) <;> simp [plan]
    · intro r
      change (∑ j, expand A D s r j * plan j) ≤ -1
      rw [Fintype.sum_sum_type]
      simp only [plan, expand, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        mul_zero, sum_const_zero, zero_add, D, mul_one]
      rw [sum_all_specialists (fun j : F => if r = j then (-1 : ℝ) else 0)]
      simp
  have hv : dotProduct C plan = -(∑ i, fee i) := by
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    simp only [C, plan, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero,
      zero_add, mul_one]
    rw [sum_all_specialists (fun i : F => -fee i), sum_neg_distrib]
  have hc : Covers (expand A D s) C fee := by
    refine ⟨hf, ?_⟩
    rintro (u | j)
    · change -1 ≤ ∑ r, (-1 : ℝ) * fee r
      simpa only [neg_one_mul, sum_neg_distrib, neg_le_neg_iff] using hfee
    · change -fee j.val ≤ ∑ r, (if r = j.val then (-1 : ℝ) else 0) * fee r
      simp [ite_mul]
  have hbill : dotProduct (fun _ : F => (-1 : ℝ)) fee = -(∑ i, fee i) := by
    simp [dotProduct, sum_neg_distrib]
  constructor
  · refine ⟨plan, hp, ?_⟩
    change 1 - ∑ i, fee i = 1 + dotProduct C plan
    rw [hv, sub_eq_add_neg]
  · rintro v ⟨y, hy, rfl⟩
    have hl := weak (A := expand A D s) (c := C) hy hc
    rw [hbill] at hl
    change 1 + dotProduct C y ≤ 1 - ∑ i, fee i
    linarith only [hl]

/-- Scaling the unit delivery gain by a positive project size and charging a
nonnegative coordination cost permits a strict gain iff the grand coalition
is present and its exact scaled gain exceeds the fee. -/
theorem scaled_gain_iff (fee : F → ℝ) (hf : ∀ i, 0 ≤ fee i)
    (hfee : ∑ i, fee i ≤ 1) {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ) (s : Finset F) :
    (∃ v ∈ deliveryGains fee s, 0 < R * v - κ) ↔
      s = univ ∧ κ < R * (1 - ∑ i, fee i) := by
  constructor
  · rintro ⟨v, hv, h⟩
    have hvpos : 0 < v := by
      by_contra! hn
      have hm := mul_nonpos_of_nonneg_of_nonpos hR.le hn
      linarith only [hm, hκ, h]
    have hs := ((saves_iff fee hf s).mp ((exists_positive_gain_iff fee s).mp
      ⟨v, hv, hvpos⟩)).1
    subst s
    have hl := (grand_gain_optimal fee hf hfee).2 hv
    exact ⟨rfl, by linarith only [h, mul_le_mul_of_nonneg_left hl hR.le]⟩
  · rintro ⟨rfl, h⟩
    exact ⟨_, (grand_gain_optimal fee hf hfee).1, sub_pos.mpr h⟩

/-- Worth relative to the incumbent, retaining the no-project option.
All proper coalitions earn zero in the complementary model. -/
def collaborationWorth (gain : ℝ) (s : Finset F) : ℝ :=
  if s = univ then max 0 gain else 0

/-- The coalition worth is the attained maximum of scaled feasible gains minus
the coordination fee and the no-project alternative zero. -/
theorem collaborationWorth_optimal (fee : F → ℝ) (hf : ∀ i, 0 ≤ fee i)
    (hfee : ∑ i, fee i ≤ 1) {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (s : Finset F) :
    IsGreatest ({0} ∪ (fun v => R * v - κ) '' deliveryGains fee s)
      (collaborationWorth (R * (1 - ∑ i, fee i) - κ) s) := by
  classical
  by_cases hs : s = univ
  · subst s
    simp only [collaborationWorth, ↓reduceIte]
    have hopt := grand_gain_optimal fee hf hfee
    constructor
    · rcases le_or_gt (R * (1 - ∑ i, fee i) - κ) 0 with hn | hn
      · rw [max_eq_left hn]
        exact Or.inl rfl
      · rw [max_eq_right hn.le]
        exact Or.inr ⟨_, hopt.1, rfl⟩
    · intro v hv
      rcases hv with h | ⟨u, hu, rfl⟩
      · have hv0 : v = 0 := h
        rw [hv0]
        exact le_max_left _ _
      · exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hopt.2 hu) hR) κ).trans
          (le_max_right _ _)
  · simp only [collaborationWorth, hs, ite_false]
    constructor
    · exact Or.inl rfl
    · intro v hv
      rcases hv with h | ⟨u, hu, rfl⟩
      · exact (show v = 0 from h).le
      · have hn := proper_gain_nonpos fee hf hs hu
        have hm := mul_nonpos_of_nonneg_of_nonpos hR hn
        linarith only [hm, hκ]

/-- No coalition receives less than its own attainable worth, and the
available incremental surplus is exactly distributed. -/
def CoversCoalitions (gain : ℝ) (pay : F → ℝ) : Prop :=
  (∑ i, pay i) = max 0 gain ∧
  ∀ s : Finset F, collaborationWorth gain s ≤ ∑ i ∈ s, pay i

/-- In this unanimity-type technology, stability is precisely nonnegative
payments summing to grand worth. This includes one-member coalitions. -/
theorem coversCoalitions_iff (gain : ℝ) (pay : F → ℝ) :
    CoversCoalitions gain pay ↔ (∑ i, pay i) = max 0 gain ∧ ∀ i, 0 ≤ pay i := by
  constructor
  · rintro ⟨hsum, h⟩
    refine ⟨hsum, fun i => ?_⟩
    have hi := h {i}
    have hl : 0 ≤ collaborationWorth gain ({i} : Finset F) := by
      unfold collaborationWorth
      split_ifs <;> simp
    simpa using hl.trans hi
  · rintro ⟨hsum, hp⟩
    refine ⟨hsum, fun s => ?_⟩
    unfold collaborationWorth
    split_ifs with hs
    · simp [hs, hsum]
    · exact sum_nonneg fun i _ => hp i

/-- Strict individually rational and stable transferable splits exist exactly
when the project creates positive net surplus. Equal division attains one. -/
theorem strict_stable_split_iff [Nonempty F] (gain : ℝ) :
    (∃ pay : F → ℝ, CoversCoalitions gain pay ∧ ∀ i, 0 < pay i) ↔ 0 < gain := by
  constructor
  · rintro ⟨pay, hp, hpos⟩
    have hs : 0 < ∑ i, pay i := sum_pos (fun i _ => hpos i) univ_nonempty
    rw [hp.1] at hs
    exact (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
  · intro hg
    have hn : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    let pay : F → ℝ := fun _ => gain / Fintype.card F
    have hpos : ∀ i, 0 < pay i := fun _ => div_pos hg hn
    have hsum : ∑ i, pay i = max 0 gain := by
      simp only [pay, sum_const, card_univ, nsmul_eq_mul, max_eq_right hg.le]
      field_simp [hn.ne']
    exact ⟨pay, (coversCoalitions_iff gain pay).mpr ⟨hsum, fun i => (hpos i).le⟩, hpos⟩

end MathEconLib.Examples.ActivityPortfolio.Delivery
