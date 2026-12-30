/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact robustness of fixed-infrastructure bills

The finite district type represents the service area (an arbitrary finite subset
can be represented by its subtype). Positive-cost user hyperedges determine
components, including isolated districts. Stable perturbations must balance on
every component. The maximal increase of any coalition's bill under a bound on
each district's change is the bound times the sum of smaller side cardinalities.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius

open Finset

variable {I B E : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- Members of a coalition lying in a component with the specified label. -/
def fiber (tag : I → B) (S : Finset I) (k : B) : Finset I :=
  S.filter (fun i => tag i = k)

/-- Component-balanced changes conserve the total bill of each component. -/
def Balanced (tag : I → B) (δ : I → ℝ) : Prop :=
  ∀ k, ∑ i ∈ fiber tag univ k, δ i = 0

/-- Number of opposite-side pairs that can be made within components. -/
def tariff (tag : I → B) (S : Finset I) : ℕ :=
  ∑ k, min (fiber tag S k).card (fiber tag (univ \ S) k).card

omit [Fintype I] [DecidableEq I] in
private theorem fiber_sum (tag : I → B) (S : Finset I) (f : I → ℝ) :
    ∑ k, ∑ i ∈ fiber tag S k, f i = ∑ i ∈ S, f i :=
  Finset.sum_fiberwise S tag f

omit [Fintype B] in
private theorem fiber_disjoint (tag : I → B) (S : Finset I) (k : B) :
    Disjoint (fiber tag S k) (fiber tag (univ \ S) k) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (mem_sdiff.mp (mem_filter.mp hj).1).2 (mem_filter.mp hi).1

omit [Fintype B] in
private theorem fiber_union (tag : I → B) (S : Finset I) (k : B) :
    fiber tag S k ∪ fiber tag (univ \ S) k = fiber tag univ k := by
  ext i
  simp only [fiber, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
  tauto

omit [Fintype B] in
private theorem balance_two_sides (tag : I → B) (S : Finset I) (δ : I → ℝ)
    (hδ : Balanced tag δ) (k : B) :
    (∑ i ∈ fiber tag S k, δ i) + ∑ i ∈ fiber tag (univ \ S) k, δ i = 0 := by
  rw [← sum_union (fiber_disjoint tag S k), fiber_union]
  exact hδ k

omit [DecidableEq I] [Fintype B] in
/-- Component balance implies global budget balance. -/
theorem sum_zero [Finite B] (tag : I → B) (δ : I → ℝ) (hδ : Balanced tag δ) :
    ∑ i, δ i = 0 := by
  let := Fintype.ofFinite B
  rw [← fiber_sum tag univ δ]
  exact sum_eq_zero fun k _ => hδ k

/-- No balanced perturbation can increase a coalition's bill by more than its tariff
times the allowed absolute change of each district. -/
theorem increase_le (tag : I → B) (S : Finset I) (δ : I → ℝ) {ε : ℝ}
    (hδ : Balanced tag δ) (hε : ∀ i, |δ i| ≤ ε) :
    ∑ i ∈ S, δ i ≤ ε * (tariff tag S : ℝ) := by
  rw [← fiber_sum tag S δ]
  unfold tariff
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro k _
  let A := fiber tag S k
  let D := fiber tag (univ \ S) k
  have ha : ∑ i ∈ A, δ i ≤ ε * (A.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ A, ε := sum_le_sum fun i _ => (le_abs_self _).trans (hε i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hd : ∑ i ∈ D, -δ i ≤ ε * (D.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ D, ε := sum_le_sum fun i _ => (neg_le_abs _).trans (hε i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  rw [sum_neg_distrib] at hd
  have hz : (∑ i ∈ A, δ i) + ∑ i ∈ D, δ i = 0 :=
    balance_two_sides tag S δ hδ k
  change ∑ i ∈ A, δ i ≤ ε * (min A.card D.card : ℕ)
  rcases le_total A.card D.card with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    linarith

private theorem fraction_bound {ε : ℝ} (hε : 0 ≤ ε) {m d : ℕ} (hm : m ≤ d) :
    0 ≤ ε * (m : ℝ) / d ∧ ε * (m : ℝ) / d ≤ ε := by
  refine ⟨div_nonneg (mul_nonneg hε (Nat.cast_nonneg _)) (Nat.cast_nonneg _), ?_⟩
  by_cases hd : d = 0
  · simp [hd, hε]
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hε)

private theorem fraction_mass (ε : ℝ) {m d : ℕ} (hm : m ≤ d) :
    (d : ℝ) * (ε * (m : ℝ) / d) = ε * m := by
  by_cases hd : d = 0
  · have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hd ▸ hm)
    simp [hd, hm0]
  · rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]

/-- The bound is attained by a uniform within-side redistribution in every
component: give total mass ε times the smaller side's size to the coalition,
and take exactly the same mass from its complement. Empty sides move zero. -/
theorem attain_increase (tag : I → B) (S : Finset I) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : I → ℝ, Balanced tag δ ∧ (∀ i, |δ i| ≤ ε) ∧
      ∑ i ∈ S, δ i = ε * (tariff tag S : ℝ) := by
  let a : B → ℕ := fun k => (fiber tag S k).card
  let d : B → ℕ := fun k => (fiber tag (univ \ S) k).card
  let m : B → ℕ := fun k => min (a k) (d k)
  let δ : I → ℝ := fun i =>
    if i ∈ S then ε * (m (tag i) : ℝ) / a (tag i)
    else -(ε * (m (tag i) : ℝ) / d (tag i))
  have hmA (k : B) : m k ≤ a k := min_le_left _ _
  have hmD (k : B) : m k ≤ d k := min_le_right _ _
  have ha (k : B) : ∑ i ∈ fiber tag S k, δ i = ε * m k := by
    calc
      _ = ∑ _i ∈ fiber tag S k, ε * (m k : ℝ) / a k := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hs, ht⟩ := mem_filter.mp hi
        simp [δ, hs, ht]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        exact fraction_mass ε (hmA k)
  have hd (k : B) : ∑ i ∈ fiber tag (univ \ S) k, δ i = -(ε * m k) := by
    calc
      _ = ∑ _i ∈ fiber tag (univ \ S) k, -(ε * (m k : ℝ) / d k) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hs, ht⟩ := mem_filter.mp hi
        simp [δ, (mem_sdiff.mp hs).2, ht]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_neg]
        congr 1
        exact fraction_mass ε (hmD k)
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro k
    rw [← fiber_union tag S k, sum_union (fiber_disjoint tag S k), ha, hd]
    ring
  · intro i
    by_cases hi : i ∈ S
    · have h := fraction_bound hε (hmA (tag i))
      simp only [δ, ite_eq_left hi, abs_of_nonneg h.1]
      exact h.2
    · have h := fraction_bound hε (hmD (tag i))
      simp only [δ, ite_eq_right hi, abs_neg, abs_of_nonneg h.1]
      exact h.2
  · rw [← fiber_sum tag S δ]
    simp_rw [ha]
    rw [← mul_sum, ← Nat.cast_sum]
    rfl

/-- The tariff is identically zero exactly when every component is a singleton
(or empty): a shared label on two distinct districts is witnessed by the first
district's singleton coalition. -/
theorem tariff_zero_iff_injective (tag : I → B) :
    (∀ S : Finset I, tariff tag S = 0) ↔ Function.Injective tag := by
  constructor
  · intro H i j htag
    by_contra hij
    have ha : (fiber tag {i} (tag i)).Nonempty := ⟨i, by simp [fiber]⟩
    have hd : (fiber tag (univ \ {i}) (tag i)).Nonempty :=
      ⟨j, by simp [fiber, Ne.symm hij, htag.symm]⟩
    have hp : 0 < min (fiber tag {i} (tag i)).card
        (fiber tag (univ \ {i}) (tag i)).card :=
      lt_min (card_pos.mpr ha) (card_pos.mpr hd)
    have hle : min (fiber tag {i} (tag i)).card (fiber tag (univ \ {i}) (tag i)).card ≤
        tariff tag {i} := by
      unfold tariff
      exact single_le_sum (f := fun k => min (fiber tag {i} k).card
        (fiber tag (univ \ {i}) k).card) (fun _ _ => Nat.zero_le _) (mem_univ (tag i))
    exact (hp.trans_le hle).ne' (H {i})
  · intro H S
    unfold tariff
    apply sum_eq_zero
    intro k _
    by_cases ha : (fiber tag S k).Nonempty
    · have hd : ¬ (fiber tag (univ \ S) k).Nonempty := by
        rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := ha
        have hi' := mem_filter.mp hi
        have hj' := mem_filter.mp hj
        have heq := H (hi'.2.trans hj'.2.symm)
        exact (mem_sdiff.mp hj'.1).2 (heq ▸ hi'.1)
      simp [not_nonempty_iff_eq_empty.mp hd]
    · simp [not_nonempty_iff_eq_empty.mp ha]

variable [Fintype E] (users : E → Finset I) (c : E → ℝ)

/-- Coalition stability requires exact cost recovery and no coalition overcharge. -/
def Stable (x : I → ℝ) : Prop :=
  (∑ i, x i) = cost users c univ ∧ ∀ S : Finset I, ∑ i ∈ S, x i ≤ cost users c S

/-- Standalone cost minus the equal-share bill received by a coalition. -/
def slack (S : Finset I) : ℝ :=
  cost users c S - ∑ i ∈ S, charge users c univ i

/-- The equal-share rule is stable. -/
theorem charge_stable (hc : ∀ e, 0 ≤ c e) :
    Stable users c (charge users c univ) :=
  ⟨budget_balance users c univ, fun S => bill_le_cost hc (subset_univ S)⟩

/-- Positive-cost components cannot be split by a component label. -/
def EdgeConstant (tag : I → B) : Prop :=
  ∀ e, 0 < c e → ∀ i ∈ users e, ∀ j ∈ users e, tag i = tag j

private theorem cost_closed_split (hc : ∀ e, 0 ≤ c e) (S : Finset I)
    (hclosed : ∀ e, 0 < c e → ∀ i ∈ users e, ∀ j ∈ users e, i ∈ S → j ∈ S) :
    cost users c S + cost users c (univ \ S) = cost users c univ := by
  unfold cost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hz : c e = 0
  · simp [hz]
  have hp : 0 < c e := lt_of_le_of_ne (hc e) (Ne.symm hz)
  by_cases hs : (S ∩ users e).Nonempty
  · obtain ⟨i, hi⟩ := hs
    have ht : ¬ ((univ \ S) ∩ users e).Nonempty := by
      rintro ⟨j, hj⟩
      exact (mem_sdiff.mp (mem_inter.mp hj).1).2
        (hclosed e hp i (mem_inter.mp hi).2 j (mem_inter.mp hj).2 (mem_inter.mp hi).1)
    have hu : (univ ∩ users e).Nonempty :=
      ⟨i, mem_inter.mpr ⟨mem_univ _, (mem_inter.mp hi).2⟩⟩
    rw [ite_eq_left (show (S ∩ users e).Nonempty from ⟨i, hi⟩), ite_eq_right ht,
      ite_eq_left hu, add_zero]
  · by_cases ht : ((univ \ S) ∩ users e).Nonempty
    · obtain ⟨j, hj⟩ := ht
      have hu : (univ ∩ users e).Nonempty :=
        ⟨j, mem_inter.mpr ⟨mem_univ _, (mem_inter.mp hj).2⟩⟩
      rw [ite_eq_right hs, ite_eq_left (show ((univ \ S) ∩ users e).Nonempty from ⟨j, hj⟩),
        ite_eq_left hu, zero_add]
    · have hu : ¬ (univ ∩ users e).Nonempty := by
        rintro ⟨i, hi⟩
        by_cases hsi : i ∈ S
        · exact hs ⟨i, mem_inter.mpr ⟨hsi, (mem_inter.mp hi).2⟩⟩
        · exact ht ⟨i, mem_inter.mpr
            ⟨mem_sdiff.mpr ⟨mem_univ _, hsi⟩, (mem_inter.mp hi).2⟩⟩
      rw [ite_eq_right hs, ite_eq_right ht, ite_eq_right hu, add_zero]

omit [Fintype B] in
/-- Every coalition-stable budget-balanced allocation fixes each positive-cost
component's total, since its standalone cost and that of its complement add. -/
theorem stable_component_total (hc : ∀ e, 0 ≤ c e) (tag : I → B)
    (hconst : EdgeConstant users c tag) (x : I → ℝ) (hx : Stable users c x) (k : B) :
    ∑ i ∈ fiber tag univ k, x i = cost users c (fiber tag univ k) := by
  let S := fiber tag univ k
  have hclosed : ∀ e, 0 < c e → ∀ i ∈ users e, ∀ j ∈ users e, i ∈ S → j ∈ S := by
    intro e he i hi j hj hS
    have ht := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _, (hconst e he i hi j hj).symm.trans ht⟩
  have hcadd := cost_closed_split users c hc S hclosed
  have hsum : (∑ i ∈ univ \ S, x i) + ∑ i ∈ S, x i = ∑ i, x i :=
    sum_sdiff (subset_univ S)
  have h1 := hx.2 S
  have h2 := hx.2 (univ \ S)
  linarith [hx.1]

omit [Fintype B] in
/-- A stable allocation can differ from equal sharing only by component-balanced
transfers, not merely by a globally balanced transfer. -/
theorem necessary_balance (hc : ∀ e, 0 ≤ c e) (tag : I → B)
    (hconst : EdgeConstant users c tag) (x : I → ℝ) (hx : Stable users c x) :
    Balanced tag (fun i => x i - charge users c univ i) := by
  intro k
  rw [sum_sub_distrib, stable_component_total users c hc tag hconst x hx,
    stable_component_total users c hc tag hconst _ (charge_stable users c hc), sub_self]

/-- All component-balanced perturbations of size at most ε preserve stability. -/
def Safe (tag : I → B) (ε : ℝ) : Prop :=
  ∀ δ : I → ℝ, Balanced tag δ → (∀ i, |δ i| ≤ ε) →
    Stable users c (fun i => charge users c univ i + δ i)

/-- Exact universal billing tolerance, including all coalitions and ties. -/
theorem safe_iff (tag : I → B) {ε : ℝ} (hε : 0 ≤ ε) :
    Safe users c tag ε ↔
      ∀ S : Finset I, ε * (tariff tag S : ℝ) ≤ slack users c S := by
  constructor
  · intro H S
    obtain ⟨δ, hbal, hbox, heq⟩ := attain_increase tag S hε
    have h := (H δ hbal hbox).2 S
    rw [sum_add_distrib, heq] at h
    unfold slack
    linarith
  · intro H δ hbal hbox
    refine ⟨?_, fun S => ?_⟩
    · rw [sum_add_distrib, budget_balance, sum_zero tag δ hbal, add_zero]
    · rw [sum_add_distrib]
      have h := (increase_le tag S δ hbal hbox).trans (H S)
      unfold slack at h
      linarith

/-! ## Actual positive-cost user components -/

/-- Adjacency in the user hypergraph, not in the physical pipe network. -/
def Adjacent (i j : I) : Prop :=
  ∃ e, 0 < c e ∧ i ∈ users e ∧ j ∈ users e

/-- Connected-component label represented by its finite vertex set. -/
noncomputable def component (i : I) : Finset I := by
  classical
  exact univ.filter (Relation.EqvGen (Adjacent users c) i)

omit [DecidableEq I] [Fintype E] in
/-- Component labels are equal exactly for vertices connected by hyperedges. -/
theorem component_eq_iff (i j : I) :
    component users c i = component users c j ↔ Relation.EqvGen (Adjacent users c) i j := by
  classical
  constructor
  · intro h
    have hj : j ∈ component users c j := by
      unfold component
      exact mem_filter.mpr ⟨mem_univ _, Relation.EqvGen.refl j⟩
    rw [← h] at hj
    exact (mem_filter.mp hj).2
  · intro h
    ext k
    unfold component
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hi => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hi,
      fun hj => Relation.EqvGen.trans _ _ _ h hj⟩

omit [DecidableEq I] [Fintype E] in
theorem component_edge_constant : EdgeConstant users c (component users c) := by
  intro e he i hi j hj
  exact (component_eq_iff users c i j).2 (Relation.EqvGen.rel i j ⟨e, he, hi, hj⟩)

/-- Genuine user-component balance is necessary for every stable tariff. -/
theorem stable_difference_balanced (hc : ∀ e, 0 ≤ c e) (x : I → ℝ)
    (hx : Stable users c x) :
    Balanced (component users c) (fun i => x i - charge users c univ i) :=
  necessary_balance users c hc _ (component_edge_constant users c) x hx

omit [Fintype I] [DecidableEq I] [Fintype E] in
private theorem connected_membership {S : Finset I}
    (hclosed : ∀ i j, Adjacent users c i j → (i ∈ S ↔ j ∈ S))
    {i j : I} (h : Relation.EqvGen (Adjacent users c) i j) : i ∈ S ↔ j ∈ S := by
  induction h with
  | rel i j h => exact hclosed i j h
  | refl i => rfl
  | symm i j _ ih => exact ih.symm
  | trans i j k _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A coalition that splits a genuine positive-cost user component has strictly
positive equal-share slack. -/
theorem slack_pos_of_tariff_pos (hc : ∀ e, 0 ≤ c e) (S : Finset I)
    (hH : 0 < tariff (component users c) S) : 0 < slack users c S := by
  classical
  by_contra! hn
  have hclosed : ∀ i j, Adjacent users c i j → (i ∈ S ↔ j ∈ S) := by
    intro i j h
    obtain ⟨e, he, hi, hj⟩ := h
    have transfer (a b : I) (ha : a ∈ users e) (hb : b ∈ users e) (has : a ∈ S) :
        b ∈ S := by
      by_contra hbs
      have hsub : S ∩ users e ⊆ univ ∩ users e := inter_subset_inter_right (subset_univ S)
      have hne : S ∩ users e ≠ univ ∩ users e := by
        intro eq
        have hb' : b ∈ univ ∩ users e := mem_inter.mpr ⟨mem_univ _, hb⟩
        rw [← eq] at hb'
        exact hbs (mem_inter.mp hb').1
      have hlt := (bill_lt_cost_iff hc (subset_univ S)).2
        ⟨e, he, ⟨a, mem_inter.mpr ⟨has, ha⟩⟩, hsub.ssubset_of_ne hne⟩
      exact (not_lt_of_ge hn) (sub_pos.mpr hlt)
    exact ⟨transfer i j hi hj, transfer j i hj hi⟩
  have hz : tariff (component users c) S = 0 := by
    unfold tariff
    apply sum_eq_zero
    intro k _
    by_cases ha : (fiber (component users c) S k).Nonempty
    · by_cases hd : (fiber (component users c) (univ \ S) k).Nonempty
      · exfalso
        obtain ⟨i, hi⟩ := ha
        obtain ⟨j, hj⟩ := hd
        have hi' := mem_filter.mp hi
        have hj' := mem_filter.mp hj
        have heq := hi'.2.trans hj'.2.symm
        have hconn := (component_eq_iff users c i j).mp heq
        exact (mem_sdiff.mp hj'.1).2 ((connected_membership users c hclosed hconn).mp hi'.1)
      · simp [not_nonempty_iff_eq_empty.mp hd]
    · simp [not_nonempty_iff_eq_empty.mp ha]
  exact hH.ne' hz

/-- In the absence of possible nonzero component-balanced changes, there is
no finite cap on the safe radius. -/
theorem unbounded_safe (hc : ∀ e, 0 ≤ c e)
    (hzero : ∀ S : Finset I, tariff (component users c) S = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    Safe users c (component users c) ε := by
  rw [safe_iff users c _ hε]
  intro S
  simp only [hzero, Nat.cast_zero, mul_zero, slack]
  exact sub_nonneg.mpr (bill_le_cost hc (subset_univ S))

/-- With at least one splittable component, the positive sharp radius is attained
as the minimum ratio over splitting coalitions. -/
theorem sharp_radius (hc : ∀ e, 0 ≤ c e)
    (hex : ∃ S : Finset I, 0 < tariff (component users c) S) :
    ∃ r : ℝ, 0 < r ∧
      (∀ ε : ℝ, 0 ≤ ε → (Safe users c (component users c) ε ↔ ε ≤ r)) ∧
      ∃ S : Finset I, 0 < tariff (component users c) S ∧
        r = slack users c S / (tariff (component users c) S : ℝ) := by
  classical
  let tag := component users c
  let ratio : Finset I → ℝ := fun S => slack users c S / (tariff tag S : ℝ)
  let cs : Finset (Finset I) := univ.filter (fun S => 0 < tariff tag S)
  let vals := cs.image ratio
  have hv : vals.Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨ratio S, mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩⟩
  let r := vals.min' hv
  obtain ⟨S, hS, hr⟩ := mem_image.mp (min'_mem vals hv)
  have hs : 0 < tariff tag S := (mem_filter.mp hS).2
  change ratio S = r at hr
  have hp : 0 < r := hr ▸ div_pos (slack_pos_of_tariff_pos users c hc S hs)
    (Nat.cast_pos.mpr hs)
  have hmin (U : Finset I) (hu : 0 < tariff tag U) : r ≤ ratio U :=
    min'_le vals _ (mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
  refine ⟨r, hp, ?_, S, hs, hr.symm⟩
  intro ε hε
  rw [safe_iff users c _ hε]
  constructor
  · intro H
    rw [← hr]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).2 (H S)
  · intro H U
    by_cases hz : tariff tag U = 0
    · change ε * (tariff tag U : ℝ) ≤ slack users c U
      rw [hz, Nat.cast_zero, mul_zero]
      exact sub_nonneg.mpr (bill_le_cost hc (subset_univ U))
    · have hu : 0 < tariff tag U := Nat.pos_of_ne_zero hz
      exact (le_div_iff₀ (Nat.cast_pos.mpr hu)).1 (H.trans (hmin U hu))

/-- There is no finite cap on the tolerance exactly when all positive-cost user
components are singleton. This includes an empty district type. -/
theorem safe_all_iff_singletons (hc : ∀ e, 0 ≤ c e) :
    (∀ ε : ℝ, 0 ≤ ε → Safe users c (component users c) ε) ↔
      Function.Injective (component users c) := by
  constructor
  · intro H
    by_contra hn
    have hex : ∃ S : Finset I, 0 < tariff (component users c) S := by
      by_contra! h
      exact hn ((tariff_zero_iff_injective _).mp fun S => Nat.eq_zero_of_le_zero (h S))
    obtain ⟨r, hr, hsafe, _⟩ := sharp_radius users c hc hex
    have hpos : 0 ≤ r + 1 := by linarith
    have hle := (hsafe (r + 1) hpos).mp (H (r + 1) hpos)
    linarith
  · intro H ε hε
    exact unbounded_safe users c hc ((tariff_zero_iff_injective _).mpr H) hε

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
