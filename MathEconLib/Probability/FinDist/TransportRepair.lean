/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal-preserving repair of finite transport tables

The abstract alternating-cycle certificate is a signed direction supported on
the discrepancy of two native finite joint distributions. The theorems below
formalize cancellation and termination, conditional on availability of such
directions. The unconditional construction of a simple alternating cycle
from balanced discrepancies is a separate obligation.

Cycle cancellation is classical network-flow decomposition (e.g. MIT 15.082J,
Network Optimization, lecture 4, 2010). No claim of historical novelty.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist.TransportRepair

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Matching row and column sums of two native finite transport tables. -/
def SameMarginals (p q : FinDist (I × J)) : Prop :=
  (∀ i, ∑ j, p (i, j) = ∑ j, q (i, j)) ∧
  (∀ j, ∑ i, p (i, j) = ∑ i, q (i, j))

/-- No mass outside the allowed cells. -/
def SupportedOn (E : Set (I × J)) (p : FinDist (I × J)) : Prop :=
  ∀ z, z ∉ E → p z = 0

/-- Native event mass on forbidden cells. -/
def badMass (E : Set (I × J)) (q : FinDist (I × J)) : ℝ := by
  classical
  exact q.probEvent Eᶜ

/-- The number of entries at which the two tables differ. -/
def disagreement (p q : FinDist (I × J)) : Finset (I × J) := by
  classical
  exact univ.filter (fun z => p z ≠ q z)

/-- The number of positive edges permitted in a simple alternating cycle. -/
def tariff (I J : Type*) [Fintype I] [Fintype J] : ℝ :=
  (min (Fintype.card I) (Fintype.card J) : ℕ)

/-- Signed alternating-cycle data, expressed as an ordinary function on the
native joint cell set, not a new probability carrier. -/
structure Direction (E : Set (I × J)) (p q : FinDist (I × J)) where
  weight : I × J → ℝ
  signed : ∀ z, weight z = 0 ∨ weight z = 1 ∨ weight z = -1
  positive : ∀ z, weight z = 1 → p z < q z
  negative : ∀ z, weight z = -1 → q z < p z
  row_balance : ∀ i, ∑ j, weight (i, j) = 0
  col_balance : ∀ j, ∑ i, weight (i, j) = 0
  hits_bad : ∃ z, z ∉ E ∧ weight z = 1
  length_bound : ∑ z, |weight z| ≤ 2 * tariff I J

private theorem same_trans {p q r : FinDist (I × J)}
    (h : SameMarginals p q) (h' : SameMarginals q r) : SameMarginals p r :=
  ⟨fun i => (h.1 i).trans (h'.1 i), fun j => (h.2 j).trans (h'.2 j)⟩

private theorem tariff_nonneg : 0 ≤ tariff I J := by
  unfold tariff
  positivity

private theorem tv_triangle (a b c : FinDist (I × J)) :
    a.tv c ≤ a.tv b + b.tv c := by
  have h : ∑ z, |a.pmf z - c.pmf z| ≤
      ∑ z, (|a.pmf z - b.pmf z| + |b.pmf z - c.pmf z|) := by
    apply sum_le_sum
    intro z _
    calc
      |a.pmf z - c.pmf z| = |(a.pmf z - b.pmf z) + (b.pmf z - c.pmf z)| := by
        congr 1
        ring
      _ ≤ _ := abs_add _ _
  rw [sum_add_distrib] at h
  unfold FinDist.tv
  linarith

private theorem tv_le_one (a b : FinDist (I × J)) : a.tv b ≤ 1 := by
  have h : ∑ z, |a.pmf z - b.pmf z| ≤ ∑ z, (a.pmf z + b.pmf z) := by
    apply sum_le_sum
    intro z _
    exact abs_le.mpr ⟨by linarith [a.nonneg z], by linarith [b.nonneg z]⟩
  rw [sum_add_distrib, a.sum_one, b.sum_one] at h
  unfold FinDist.tv
  linarith

private theorem supported_badMass_zero (E : Set (I × J)) (a : FinDist (I × J))
    (ha : SupportedOn E a) : badMass E a = 0 := by
  classical
  unfold badMass FinDist.probEvent
  exact sum_eq_zero fun z hz => ha z (mem_filter.mp hz).2

/-- Cancel one supplied conformal cycle by its positive bottleneck. This gives
a smaller disagreement support, preserves both marginals, and charges its
total variation cost to the decrease in forbidden mass. -/
theorem cancel_direction (E : Set (I × J)) (p q : FinDist (I × J))
    (hp : SupportedOn E p) (C : Direction E p q) :
    ∃ r : FinDist (I × J), SameMarginals q r ∧
      (disagreement p r).card < (disagreement p q).card ∧
      q.tv r ≤ tariff I J * (badMass E q - badMass E r) := by
  classical
  let S := univ.filter (fun z : I × J => C.weight z ≠ 0)
  obtain ⟨bad, hbad, hbadw⟩ := C.hits_bad
  have hS : S.Nonempty := ⟨bad, mem_filter.mpr ⟨mem_univ _, by rw [hbadw]; norm_num⟩⟩
  obtain ⟨z₀, hz₀, hmin⟩ := S.exists_min_image (fun z => |q z - p z|) hS
  let λ := |q z₀ - p z₀|
  have hvalue₀ : C.weight z₀ ≠ 0 := (mem_filter.mp hz₀).2
  have hλ : 0 < λ := by
    rcases C.signed z₀ with h | h | h
    · exact (hvalue₀ h).elim
    · exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (C.positive z₀ h)))
    · exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt (C.negative z₀ h)))
  have hle (z : I × J) (hz : C.weight z ≠ 0) : λ ≤ |q z - p z| :=
    hmin z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  let mass (z : I × J) := q z - λ * C.weight z
  have hpos (z : I × J) (hz : C.weight z = 1) :
      p z ≤ mass z ∧ mass z ≤ q z := by
    have hd := C.positive z hz
    have hl := hle z (by rw [hz]; norm_num)
    rw [abs_of_pos (sub_pos.mpr hd)] at hl
    dsimp [mass]
    rw [hz, mul_one]
    constructor <;> linarith
  have hneg (z : I × J) (hz : C.weight z = -1) :
      q z ≤ mass z ∧ mass z ≤ p z := by
    have hd := C.negative z hz
    have hl := hle z (by rw [hz]; norm_num)
    rw [abs_of_neg (sub_neg.mpr hd)] at hl
    dsimp [mass]
    rw [hz]
    constructor <;> linarith
  have hmass : ∀ z, 0 ≤ mass z := by
    intro z
    rcases C.signed z with h | h | h
    · simpa [mass, h] using q.nonneg z
    · exact (p.nonneg z).trans (hpos z h).1
    · exact (q.nonneg z).trans (hneg z h).1
  have hbalance : ∑ z, C.weight z = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [C.row_balance, sum_const_zero]
  have hsum : ∑ z, mass z = 1 := by
    change ∑ z, (q z - λ * C.weight z) = 1
    have hq : ∑ z, q z = 1 := q.sum_one
    rw [sum_sub_distrib, ← mul_sum, hbalance, mul_zero, sub_zero, hq]
  let r : FinDist (I × J) := ⟨mass, hmass, hsum⟩
  have hr (z : I × J) : r z = mass z := rfl
  have hmarg : SameMarginals q r := by
    constructor
    · intro i
      simp only [hr, mass, sum_sub_distrib, ← mul_sum, C.row_balance, mul_zero, sub_zero]
    · intro j
      simp only [hr, mass, sum_sub_distrib, ← mul_sum, C.col_balance, mul_zero, sub_zero]
  have hsub : disagreement p r ⊆ disagreement p q := by
    intro z hz
    simp only [disagreement, mem_filter, mem_univ, true_and] at hz ⊢
    intro heq
    have hw : C.weight z = 0 := by
      rcases C.signed z with h | h | h
      · exact h
      · exact (ne_of_lt (C.positive z h) heq).elim
      · exact (ne_of_gt (C.negative z h) heq).elim
    exact hz (by rw [hr, mass, hw, mul_zero, sub_zero]; exact heq)
  have hz_old : z₀ ∈ disagreement p q := by
    simp only [disagreement, mem_filter, mem_univ, true_and]
    rcases C.signed z₀ with h | h | h
    · exact (hvalue₀ h).elim
    · exact ne_of_lt (C.positive z₀ h)
    · exact ne_of_gt (C.negative z₀ h)
  have hz_new : z₀ ∉ disagreement p r := by
    have heq : p z₀ = r z₀ := by
      rw [hr, mass]
      rcases C.signed z₀ with h | h | h
      · exact (hvalue₀ h).elim
      · rw [h, mul_one]
        dsimp only [λ]
        rw [abs_of_pos (sub_pos.mpr (C.positive z₀ h))]
        ring
      · rw [h]
        dsimp only [λ]
        rw [abs_of_neg (sub_neg.mpr (C.negative z₀ h))]
        ring
    simp [disagreement, heq]
  have hcard : (disagreement p r).card < (disagreement p q).card :=
    card_lt_card (ssubset_iff_subset_ne.mpr
      ⟨hsub, fun he => hz_new (he.symm ▸ hz_old)⟩)
  have htv : q.tv r = λ * (∑ z, |C.weight z|) / 2 := by
    unfold FinDist.tv
    have hz (z : I × J) : |q.pmf z - r.pmf z| = λ * |C.weight z| := by
      change |q z - r z| = _
      rw [hr, mass, show q z - (q z - λ * C.weight z) = λ * C.weight z by ring,
        abs_mul, abs_of_pos hλ]
    simp_rw [hz]
    rw [← mul_sum]
  have hbad_nonneg (z : I × J) (hz : z ∉ E) : 0 ≤ C.weight z := by
    rcases C.signed z with h | h | h
    · rw [h]
    · rw [h]; norm_num
    · have hn := C.negative z h
      rw [hp z hz] at hn
      exact (not_lt_of_ge (q.nonneg z) hn).elim
  have hbad_sum : 1 ≤ ∑ z ∈ univ.filter (fun z : I × J => z ∈ Eᶜ), C.weight z := by
    have hmem : bad ∈ univ.filter (fun z : I × J => z ∈ Eᶜ) :=
      mem_filter.mpr ⟨mem_univ _, hbad⟩
    simpa only [hbadw] using
      (single_le_sum (f := C.weight)
        (fun z hz => hbad_nonneg z (mem_filter.mp hz).2) hmem)
  have hdecrease : λ ≤ badMass E q - badMass E r := by
    have hident : badMass E q - badMass E r =
        λ * (∑ z ∈ univ.filter (fun z : I × J => z ∈ Eᶜ), C.weight z) := by
      unfold badMass FinDist.probEvent
      simp only [hr, mass, sum_sub_distrib, ← mul_sum]
      ring
    rw [hident]
    nlinarith only [mul_le_mul_of_nonneg_left hbad_sum hλ.le]
  have hcost : q.tv r ≤ tariff I J * λ := by
    rw [htv]
    nlinarith only [mul_le_mul_of_nonneg_left C.length_bound hλ.le]
  exact ⟨r, hmarg, hcard,
    hcost.trans (mul_le_mul_of_nonneg_left hdecrease tariff_nonneg)⟩

/-- Conditional repair theorem: if each remaining bad table with the given
marginals admits a conformal cycle, the native repair exists with the sharp
dimension-dependent bound. The missing geometric existence theorem concerns
only the hypothesis `directions`, not the cancellation or bound. -/
theorem exists_repair_of_directions (E : Set (I × J)) (p q : FinDist (I × J))
    (hp : SupportedOn E p) (hm : SameMarginals p q)
    (directions : ∀ a : FinDist (I × J), SameMarginals p a →
      ¬ SupportedOn E a → Nonempty (Direction E p a)) :
    ∃ r : FinDist (I × J), SameMarginals q r ∧ SupportedOn E r ∧
      q.tv r ≤ min 1 (tariff I J * badMass E q) := by
  classical
  have H : ∀ n : ℕ, ∀ a : FinDist (I × J), SameMarginals p a →
      (disagreement p a).card = n →
      ∃ r : FinDist (I × J), SameMarginals a r ∧ SupportedOn E r ∧
        a.tv r ≤ tariff I J * badMass E a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha hcount
      by_cases hs : SupportedOn E a
      · refine ⟨a, ⟨fun _ => rfl, fun _ => rfl⟩, hs, ?_⟩
        rw [supported_badMass_zero E a hs, mul_zero]
        simp [FinDist.tv]
      · obtain ⟨C⟩ := directions a ha hs
        obtain ⟨b, hab, hbcard, hcost⟩ := cancel_direction E p a hp C
        have hb : SameMarginals p b := same_trans ha hab
        obtain ⟨r, hbr, hr, hbound⟩ :=
          ih (disagreement p b).card (by rw [← hcount]; exact hbcard) b hb rfl
        refine ⟨r, same_trans hab hbr, hr, (tv_triangle a b r).trans ?_⟩
        calc
          a.tv b + b.tv r ≤ tariff I J * (badMass E a - badMass E b) +
              tariff I J * badMass E b := add_le_add hcost hbound
          _ = tariff I J * badMass E a := by ring
  obtain ⟨r, hqr, hr, hcost⟩ := H (disagreement p q).card q hm rfl
  exact ⟨r, hqr, hr, le_min (tv_le_one q r) hcost⟩


section ReturnPath

variable {V : Type*} [Fintype V]

/-- In a finite nonnegative balanced directed flow, every positive edge
admits a return walk of positive edges. The proof is a balance-cut
contradiction, with no graph or probability carrier required. -/
theorem return_reachable (w : V → V → ℝ) (hn : ∀ a b, 0 ≤ w a b)
    (hb : ∀ a, ∑ b, w a b = ∑ b, w b a) {x y : V} (hxy : 0 < w x y) :
    Relation.ReflTransGen (fun a b => 0 < w a b) y x := by
  classical
  let R := univ.filter (fun a : V => Relation.ReflTransGen (fun a b => 0 < w a b) y a)
  have hy : y ∈ R := mem_filter.mpr ⟨mem_univ _, .refl⟩
  by_contra hx
  have hxR : x ∉ R := fun h => hx (mem_filter.mp h).2
  have hclosed (a b : V) (ha : a ∈ R) (hab : 0 < w a b) : b ∈ R :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.tail hab⟩
  have hout (a : V) (ha : a ∈ R) : ∑ b, w a b = ∑ b ∈ R, w a b := by
    symm
    apply sum_filter_of_ne
    intro b _ hne
    exact (mem_filter.mp (hclosed a b ha (lt_of_le_of_ne (hn a b) hne.symm))).2
  have htotal : ∑ a ∈ R, ∑ b, w b a = ∑ a ∈ R, ∑ b ∈ R, w b a := by
    calc
      _ = ∑ a ∈ R, ∑ b, w a b :=
        sum_congr rfl fun a _ => (hb a).symm
      _ = ∑ a ∈ R, ∑ b ∈ R, w a b := sum_congr rfl hout
      _ = _ := sum_comm
  have hin (a : V) : (∑ b ∈ R, w b a) + w x a ≤ ∑ b, w b a := by
    calc
      _ = ∑ b ∈ insert x R, w b a := by rw [sum_insert hxR]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun b _ _ => hn b a)
  have hsum : (∑ a ∈ R, ∑ b ∈ R, w b a) + ∑ a ∈ R, w x a ≤
      ∑ a ∈ R, ∑ b, w b a := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => hin a
  have hypos : 0 < ∑ a ∈ R, w x a :=
    hxy.trans_le (single_le_sum (fun a _ => hn x a) hy)
  linarith only [htotal, hsum, hypos]

/-- Formal intermediate step: a positive directed edge has a return walk
under the row/column discrepancy orientation, obtained by the preceding
balance cut lemma. -/
theorem bad_edge_return_walk (p q : FinDist (I × J)) (hm : SameMarginals p q)
    {i : I} {j : J} (hij : 0 < q (i, j) - p (i, j)) :
    Relation.ReflTransGen
      (fun a b : Sum I J =>
        match a, b with
        | .inl u, .inr v => 0 < q (u, v) - p (u, v)
        | .inr v, .inl u => 0 < p (u, v) - q (u, v)
        | _, _ => False)
      (.inr j) (.inl i) := by
  classical
  let w : Sum I J → Sum I J → ℝ := fun a b =>
    match a, b with
    | .inl u, .inr v => max (q (u, v) - p (u, v)) 0
    | .inr v, .inl u => max (p (u, v) - q (u, v)) 0
    | _, _ => 0
  have hn : ∀ a b, 0 ≤ w a b := by
    intro a b
    cases a <;> cases b <;> simp [w]
  have hsplit (a b : ℝ) : max (a - b) 0 - max (b - a) 0 = a - b := by
    rcases le_total a b with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hb : ∀ a, ∑ b, w a b = ∑ b, w b a := by
    intro a
    cases a with
    | inl u =>
      simp only [Fintype.sum_sum_type, w, sum_const_zero, zero_add]
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib]
      simp_rw [hsplit]
      rw [sum_sub_distrib, hm.1 u, sub_self]
    | inr v =>
      simp only [Fintype.sum_sum_type, w, sum_const_zero, add_zero]
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib]
      simp_rw [hsplit]
      rw [sum_sub_distrib, hm.2 v, sub_self]
  have he : 0 < w (.inl i) (.inr j) := by
    change 0 < max (q (i, j) - p (i, j)) 0
    exact hij.trans_le (le_max_left _ _)
  have h := return_reachable w hn hb he
  apply h.mono
  intro a b hab
  cases a <;> cases b <;> simpa [w] using hab

end ReturnPath

end MathEconLib.Probability.FinDist.TransportRepair
