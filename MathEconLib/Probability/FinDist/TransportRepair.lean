/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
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
the discrepancy of two native finite joint distributions. The argument decomposes into cancellation and termination given a signed
direction, a finite balance-cut return walk, loop-free route extraction, and
conversion to a zero-one circulation of degree at most one. Together these
produce an unconditional repair theorem.



Sharpness over the reals (written general family): for n ≥ 2 take uniform
diagonal mass p and the cyclic shift q, with E the diagonal plus the
superdiagonal. Along the last row and backwards by the uniform column
marginals the only E-supported coupling is p. For q_t = (1-t)p+tq,
0 < t ≤ 1, the forbidden mass is t/n and TV(q_t,p)=t. Extra rows or
columns of zero marginal mass embed the square in a larger rectangle.
For the squared-distance instance, the slack at cell (i,j) for
f(i)=i²/2+i/2 and g(j)=j²/2-j/2 is (j-i)(j-i-1)/2; it is nonnegative
on integer cells and has the stated tight set. The wrap cell has slack
n(n-1)/2 and the squared-cost gap is t(n-1).
The concrete two-row case is the native Lean regression; the general
sharpness family here is a written calculation, not another Lean claim.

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
dimension-dependent bound. The geometric existence theorem below discharges `directions`. -/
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
    | ind n ih =>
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
  cases a with
  | inl a =>
    cases b with
    | inl b => simpa [w] using hab
    | inr b =>
      change 0 < max (q (a, b) - p (a, b)) 0 at hab
      exact (lt_max_iff.mp hab).resolve_right (lt_irrefl 0)
  | inr a =>
    cases b with
    | inl b =>
      change 0 < max (p (b, a) - q (b, a)) 0 at hab
      exact (lt_max_iff.mp hab).resolve_right (lt_irrefl 0)
    | inr b => simpa [w] using hab

end ReturnPath


section SimpleReturn

variable {V : Type*}

/-- A private proof certificate for a loop-free directed vertex list. -/
private inductive Route (R : V → V → Prop) : V → V → List V → Prop
  | nil (a : V) : Route R a a [a]
  | cons {a b c : V} {l : List V} :
      R a b → Route R b c l → a ∉ l → Route R a c (a :: l)

private theorem Route.start_mem {R : V → V → Prop} {a b : V} {l : List V}
    (h : Route R a b l) : a ∈ l := by
  cases h <;> simp

private theorem Route.end_mem {R : V → V → Prop} {a b : V} {l : List V}
    (h : Route R a b l) : b ∈ l := by
  induction h with
  | nil a => simp
  | cons _ _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem Route.suffix {R : V → V → Prop} {a b : V} {l : List V}
    (h : Route R a b l) {x : V} (hx : x ∈ l) : ∃ l', Route R x b l' := by
  induction h with
  | nil a =>
    have he : x = a := by simpa using hx
    subst x
    exact ⟨[a], .nil a⟩
  | @cons a c b l hac hl ha ih =>
    rcases List.mem_cons.mp hx with he | hx'
    · subst x
      exact ⟨a :: l, .cons hac hl ha⟩
    · exact ih hx'

private theorem exists_route {R : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen R a b) : ∃ l, Route R a b l := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], .nil b⟩
  | @head a c hac hc ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases ha : a ∈ l
    · exact hl.suffix ha
    · exact ⟨a :: l, .cons hac hl ha⟩

variable [Fintype V]

/-- A finite directed cycle as a zero-one edge-flow with bounded degree.
The carrier is just an ordinary function on vertex pairs. -/
structure CycleFlow (R : V → V → Prop) (x y : V) where
  edge : V → V → ℝ
  binary : ∀ a b, edge a b = 0 ∨ edge a b = 1
  allowed : ∀ a b, edge a b = 1 → R a b
  contains : edge x y = 1
  balance : ∀ a, ∑ b, edge a b = ∑ b, edge b a
  out_le_one : ∀ a, ∑ b, edge a b ≤ 1
  in_le_one : ∀ a, ∑ b, edge b a ≤ 1

open scoped Classical in
private structure RouteFlow (R : V → V → Prop) (a b : V) (l : List V) where
  edge : V → V → ℝ
  binary : ∀ u v, edge u v = 0 ∨ edge u v = 1
  allowed : ∀ u v, edge u v = 1 → R u v
  off_list : ∀ u, u ∉ l → ∀ v, edge u v = 0 ∧ edge v u = 0
  out_eq : ∀ u, ∑ v, edge u v = if u ∈ l ∧ u ≠ b then 1 else 0
  in_eq : ∀ u, ∑ v, edge v u = if u ∈ l ∧ u ≠ a then 1 else 0

private theorem Route.exists_flow {R : V → V → Prop} {a b : V} {l : List V}
    (h : Route R a b l) : Nonempty (RouteFlow R a b l) := by
  classical
  induction h with
  | nil a =>
    refine ⟨⟨fun _ _ => 0, fun _ _ => Or.inl rfl, ?_,
      fun _ _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩⟩
    · intro u v hv
      norm_num at hv
    · intro u
      simp
    · intro u
      simp
  | @cons a c b l hac hl ha ih =>
    obtain ⟨F⟩ := ih
    have hc : c ∈ l := hl.start_mem
    have hb : b ∈ l := hl.end_mem
    have hacne : a ≠ c := fun he => ha (he.symm ▸ hc)
    have habne : a ≠ b := fun he => ha (he.symm ▸ hb)
    let g (u v : V) : ℝ := F.edge u v + if u = a ∧ v = c then 1 else 0
    have hout (u : V) : ∑ v, g u v = (∑ v, F.edge u v) + if u = a then 1 else 0 := by
      simp only [g, sum_add_distrib]
      by_cases he : u = a
      · simp [he, sum_ite_eq']
      · simp [he]
    have hin (v : V) : ∑ u, g u v = (∑ u, F.edge u v) + if v = c then 1 else 0 := by
      simp only [g, sum_add_distrib]
      by_cases he : v = c
      · simp [he, sum_ite_eq']
      · simp [he]
    refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro u v
      by_cases he : u = a ∧ v = c
      · obtain ⟨rfl, rfl⟩ := he
        right
        simp [g, (F.off_list a ha c).1]
      · simpa [g, he] using F.binary u v
    · intro u v h1
      by_cases he : u = a ∧ v = c
      · obtain ⟨rfl, rfl⟩ := he
        exact hac
      · exact F.allowed u v (by simpa [g, he] using h1)
    · intro u hu v
      simp only [List.mem_cons, not_or] at hu
      have huc : u ≠ c := fun he => hu.2 (he.symm ▸ hc)
      obtain ⟨h1, h2⟩ := F.off_list u hu.2 v
      simp [g, hu.1, huc, h1, h2]
    · intro u
      rw [hout, F.out_eq]
      by_cases he : u = a
      · subst u
        simp [ha, habne]
      · simp [List.mem_cons, he]
    · intro u
      rw [hin, F.in_eq]
      by_cases he : u = a
      · subst u
        simp [ha, hacne]
      · by_cases hc' : u = c
        · subst u
          simp [hc, he]
        · simp [List.mem_cons, he, hc']

/-- A positive edge with a return walk belongs to a zero-one directed
cycle. The route construction discards loops by taking the suffix starting
at an already visited vertex. -/
theorem exists_cycleFlow {R : V → V → Prop} {x y : V}
    (hxy : R x y) (hyx : Relation.ReflTransGen R y x) :
    Nonempty (CycleFlow R x y) := by
  classical
  obtain ⟨l, hl⟩ := exists_route hyx
  obtain ⟨F⟩ := hl.exists_flow
  have hx : x ∈ l := hl.end_mem
  have hy : y ∈ l := hl.start_mem
  have hzero : ∀ v, F.edge x v = 0 := by
    intro v
    have hsum : ∑ v, F.edge x v = 0 := by rw [F.out_eq]; simp
    have hn (v : V) : 0 ≤ F.edge x v := by
      rcases F.binary x v with h | h <;> rw [h] <;> norm_num
    have hle := single_le_sum (fun v _ => hn v) (mem_univ v)
    rw [hsum] at hle
    exact le_antisymm hle (hn v)
  let g (u v : V) : ℝ := F.edge u v + if u = x ∧ v = y then 1 else 0
  have hout (u : V) : ∑ v, g u v = if u ∈ l then 1 else 0 := by
    simp only [g, sum_add_distrib, F.out_eq]
    by_cases hu : u = x
    · subst u
      simp [hx, sum_ite_eq']
    · simp [hu]
  have hin (v : V) : ∑ u, g u v = if v ∈ l then 1 else 0 := by
    simp only [g, sum_add_distrib, F.in_eq]
    by_cases hv : v = y
    · subst v
      simp [hy, sum_ite_eq']
    · simp [hv]
  refine ⟨⟨g, ?_, ?_, ?_, fun u => (hout u).trans (hin u).symm, ?_, ?_⟩⟩
  · intro u v
    by_cases he : u = x ∧ v = y
    · obtain ⟨rfl, rfl⟩ := he
      right
      simp [g, hzero]
    · simpa [g, he] using F.binary u v
  · intro u v hv
    by_cases he : u = x ∧ v = y
    · obtain ⟨rfl, rfl⟩ := he
      exact hxy
    · exact F.allowed u v (by simpa [g, he] using hv)
  · simp [g, hzero]
  · intro u
    rw [hout]
    split <;> norm_num
  · intro u
    rw [hin]
    split <;> norm_num

end SimpleReturn


/-- Every discrepancy table with the fixed marginals and positive forbidden
mass admits a conformal alternating-cycle direction. A positive forbidden edge
has a positive return walk; deleting loops and closing the edge gives a
zero-one flow with at most one incoming and outgoing edge at each vertex. -/
theorem exists_direction (E : Set (I × J)) (p q : FinDist (I × J))
    (hp : SupportedOn E p) (hm : SameMarginals p q) (hbad : ¬ SupportedOn E q) :
    Nonempty (Direction E p q) := by
  classical
  change ¬ ∀ z, z ∉ E → q z = 0 at hbad
  push Not at hbad
  obtain ⟨⟨i, j⟩, hz, hq⟩ := hbad
  have hij : 0 < q (i, j) - p (i, j) := by
    rw [hp (i, j) hz, sub_zero]
    exact lt_of_le_of_ne (q.nonneg (i, j)) hq.symm
  let R : Sum I J → Sum I J → Prop := fun a b =>
    match a, b with
    | .inl u, .inr v => 0 < q (u, v) - p (u, v)
    | .inr v, .inl u => 0 < p (u, v) - q (u, v)
    | _, _ => False
  have hreturn : Relation.ReflTransGen R (.inr j) (.inl i) :=
    bad_edge_return_walk p q hm hij
  have he : R (.inl i) (.inr j) := hij
  obtain ⟨C⟩ := exists_cycleFlow he hreturn
  have hnonneg (a b : Sum I J) : 0 ≤ C.edge a b := by
    rcases C.binary a b with h | h <;> rw [h] <;> norm_num
  have hll (u v : I) : C.edge (.inl u) (.inl v) = 0 := by
    rcases C.binary (.inl u) (.inl v) with h | h
    · exact h
    · exact False.elim (show False from C.allowed (.inl u) (.inl v) h)
  have hrr (u v : J) : C.edge (.inr u) (.inr v) = 0 := by
    rcases C.binary (.inr u) (.inr v) with h | h
    · exact h
    · exact False.elim (show False from C.allowed (.inr u) (.inr v) h)
  let A (u : I) (v : J) := C.edge (.inl u) (.inr v)
  let B (u : I) (v : J) := C.edge (.inr v) (.inl u)
  have hA (u : I) (v : J) : A u v = 0 ∨ A u v = 1 :=
    C.binary (.inl u) (.inr v)
  have hB (u : I) (v : J) : B u v = 0 ∨ B u v = 1 :=
    C.binary (.inr v) (.inl u)
  have hAp (u : I) (v : J) (h : A u v = 1) : p (u, v) < q (u, v) :=
    sub_pos.mp (C.allowed (.inl u) (.inr v) h)
  have hBp (u : I) (v : J) (h : B u v = 1) : q (u, v) < p (u, v) :=
    sub_pos.mp (C.allowed (.inr v) (.inl u) h)
  have hrow (u : I) : ∑ v, A u v = ∑ v, B u v := by
    simpa only [Fintype.sum_sum_type, hll, sum_const_zero, zero_add] using
      C.balance (.inl u)
  have hcol (v : J) : ∑ u, A u v = ∑ u, B u v := by
    symm
    simpa only [Fintype.sum_sum_type, hrr, sum_const_zero, add_zero] using
      C.balance (.inr v)
  have hrow_le (u : I) : ∑ v, A u v ≤ 1 := by
    simpa only [Fintype.sum_sum_type, hll, sum_const_zero, zero_add] using
      C.out_le_one (.inl u)
  have hcol_le (v : J) : ∑ u, A u v ≤ 1 := by
    simpa only [Fintype.sum_sum_type, hrr, sum_const_zero, add_zero] using
      C.in_le_one (.inr v)
  have hsumI : (∑ u, ∑ v, A u v) ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun u _ => hrow_le u
      _ = _ := by simp
  have hsumJ : (∑ u, ∑ v, A u v) ≤ (Fintype.card J : ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : J, (1 : ℝ) := sum_le_sum fun v _ => hcol_le v
      _ = _ := by simp
  have hcap : (∑ u, ∑ v, A u v) ≤ tariff I J := by
    simp only [tariff, Nat.cast_min]
    exact le_min hsumI hsumJ
  let d (z : I × J) := A z.1 z.2 - B z.1 z.2
  refine ⟨⟨d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨u, v⟩
    rcases hA u v with ha | ha <;> rcases hB u v with hb | hb <;>
      norm_num [d, ha, hb]
  · rintro ⟨u, v⟩ h
    rcases hA u v with ha | ha
    · have hn := hnonneg (.inr v) (.inl u)
      change A u v - B u v = 1 at h
      change 0 ≤ B u v at hn
      rw [ha] at h
      linarith
    · exact hAp u v ha
  · rintro ⟨u, v⟩ h
    rcases hB u v with hb | hb
    · have hn := hnonneg (.inl u) (.inr v)
      change A u v - B u v = -1 at h
      change 0 ≤ A u v at hn
      rw [hb] at h
      linarith
    · exact hBp u v hb
  · intro u
    simp only [d, sum_sub_distrib, hrow, sub_self]
  · intro v
    simp only [d, sum_sub_distrib, hcol, sub_self]
  · refine ⟨(i, j), hz, ?_⟩
    have ha : A i j = 1 := C.contains
    have hb : B i j = 0 := by
      rcases hB i j with h | h
      · exact h
      · exact (not_lt_of_ge (hAp i j ha).le (hBp i j h)).elim
    simp [d, ha, hb]
  · rw [Fintype.sum_prod_type]
    calc
      (∑ u, ∑ v, |d (u, v)|) ≤ ∑ u, ∑ v, (A u v + B u v) := by
        apply sum_le_sum
        intro u _
        apply sum_le_sum
        intro v _
        have ha : 0 ≤ A u v := hnonneg (.inl u) (.inr v)
        have hb : 0 ≤ B u v := hnonneg (.inr v) (.inl u)
        change |A u v - B u v| ≤ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2 * (∑ u, ∑ v, A u v) := by
        simp only [sum_add_distrib, ← hrow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap (by norm_num)

/-- Every finite transport table with the same marginals as a supported
reference can be repaired to supported cells, at variation cost bounded by
the forbidden mass times the smaller number of rows and columns, capped at
one. The proof uses finite conformal alternating-cycle cancellation. -/
theorem exists_supported_repair (E : Set (I × J)) (p q : FinDist (I × J))
    (hp : SupportedOn E p) (hm : SameMarginals p q) :
    ∃ r : FinDist (I × J), SameMarginals q r ∧ SupportedOn E r ∧
      q.tv r ≤ min 1 (tariff I J * badMass E q) :=
  exists_repair_of_directions E p q hp hm (fun a ha hs => exists_direction E p a hp ha hs)

end MathEconLib.Probability.FinDist.TransportRepair
