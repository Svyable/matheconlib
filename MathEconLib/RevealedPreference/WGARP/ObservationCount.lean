/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.PricePattern
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-!
# Sharp observation cost of full and empty WGARP demand

At fixed prices, a move from full to empty demand requires three historical
purchases whose costs lie in the intervening half-open interval. Earlier
purchases cannot obstruct any prediction after a full budget, and any two
newly affordable purchases admit a common prediction. Alternating budgets
force these triples to be disjoint. The construction in `PricePattern`
attains the resulting worst-case bound in every dimension at least three.

With three observations, a whole closed interval of positive incomes can be
excluded exactly when the ratio of endpoints is strictly below three halves.
Four observations require a ratio strictly below seven quarters. With at
least four goods this is sharp, as the fourth purchase can become affordable
just before the original three cease to exclude demand.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {n : ℕ} {T : Type*}

namespace ObservationCount

variable (D : Dataset n T) (p : Bundle n) (w : ℝ)

private def passes (t : T) (x : Bundle n) : Prop :=
  expenditure D t (D.choice t) ≤ expenditure D t x ∧
    (dot p (D.choice t) < w → expenditure D t (D.choice t) < expenditure D t x)

private theorem tests (hD : WGARP D) (hp : ∀ i, 0 < p i)
    (x : Bundle n) (hx : Nonnegative x) (e : dot p x = w) :
    WGARP (D.withPurchase p hp x hx) ↔
      ∀ t, dot p (D.choice t) ≤ w → passes D p w t x := by
  let E := D.withPurchase p hp x hx
  have a (t : T) : expenditureGap E none (some t) = w - dot p (D.choice t) := by
    rw [← e]
    exact expenditureGap_eq E none (some t)
  have b (t : T) : expenditureGap E (some t) none =
      expenditure D t (D.choice t) - expenditure D t x := expenditureGap_eq E (some t) none
  change WGARP E ↔ _
  constructor
  · intro H t ht
    have l := H (some t) none
    have r := H none (some t)
    rw [a, b, sub_nonneg, sub_nonpos] at l r
    exact ⟨l ht, fun h => lt_of_not_ge fun k => h.not_ge (r k)⟩
  · rintro H (_ | s) (_ | t) h
    · simp
    · rw [b, sub_nonneg] at h
      rw [a, sub_nonpos]
      exact le_of_not_gt fun lt => ((H t lt.le).2 lt).not_ge h
    · rw [a, sub_nonneg] at h
      rw [b, sub_nonpos]
      exact (H s h).1
    · exact hD s t h

/-- Spend the slack of any affordable purchase on a single good. -/
private theorem fill (hn : 0 < n) (hp : ∀ i, 0 < p i)
    (y : Bundle n) (hy : Nonnegative y) (h : dot p y ≤ w) :
    ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ y ≤ x ∧ (dot p y < w → y < x) := by
  let i : Fin n := ⟨0, hn⟩
  let z : Bundle n := Pi.single i ((w - dot p y) / p i)
  have hz : Nonnegative z := by
    intro j
    simp only [z, Pi.single_apply, Pi.zero_apply]
    split
    · exact div_nonneg (sub_nonneg.mpr h) (hp i).le
    · exact le_rfl
  have e : dot p (y + z) = w := by
    rw [dot, dotProduct_add]
    have ez : dot p z = w - dot p y := by
      simp [z, dot, dotProduct, Pi.single_apply, mul_ite, mul_div_cancel₀ _ (hp i).ne']
    change dot p y + dot p z = w
    rw [ez, add_sub_cancel]
  have l : y ≤ y + z := le_add_of_nonneg_right hz
  refine ⟨y + z, hy.trans l, e, l, fun lt => l.lt_of_ne ?_⟩
  intro eq
  exact lt.ne ((congrArg (dot p) eq).trans e)

private theorem pair (hn : 0 < n) (hp : ∀ i, 0 < p i) (hD : WGARP D)
    (s t : T) (hs : dot p (D.choice s) ≤ w) (ht : dot p (D.choice t) ≤ w) :
    ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ passes D p w s x ∧ passes D p w t x := by
  have win (a b : T) (ha : dot p (D.choice a) ≤ w)
      (h : expenditure D b (D.choice b) ≤ expenditure D b (D.choice a))
      (tie : expenditure D b (D.choice b) = expenditure D b (D.choice a) →
        dot p (D.choice b) < w → dot p (D.choice a) < w) :
      ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ passes D p w a x ∧ passes D p w b x := by
    obtain ⟨x, hx, e, l, r⟩ := fill p w hn hp _ (D.choice_nonneg a) ha
    have le (i : T) : expenditure D i (D.choice a) ≤ expenditure D i x := by
      rcases l.eq_or_lt with eq | lt
      · rw [eq]
      · exact (expenditure_strictlyIncreasing D i lt).le
    refine ⟨x, hx, e, ⟨le a, fun lt => expenditure_strictlyIncreasing D a (r lt)⟩,
      h.trans (le b), ?_⟩
    intro lt
    rcases h.lt_or_eq with strict | eq
    · exact strict.trans_le (le b)
    · exact eq.trans_lt (expenditure_strictlyIncreasing D b (r (tie eq lt)))
  have rev (h : expenditure D s (D.choice s) ≤ expenditure D s (D.choice t))
      (tie : expenditure D s (D.choice s) = expenditure D s (D.choice t) →
        dot p (D.choice s) < w → dot p (D.choice t) < w) := win t s ht h tie
  rcases lt_or_ge (expenditure D t (D.choice t)) (expenditure D t (D.choice s)) with h | h
  · exact win s t hs h.le (fun e => (h.ne e).elim)
  have k := hD s t
  rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at k
  by_cases a : dot p (D.choice s) < w
  · rcases (k h).lt_or_eq with l | l
    · obtain ⟨x, hx, e, u, v⟩ := rev l.le (fun eq => (l.ne eq).elim)
      exact ⟨x, hx, e, v, u⟩
    · have r := hD t s
      rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at r
      exact win s t hs (r l.ge) (fun _ _ => a)
  · obtain ⟨x, hx, e, u, v⟩ := rev (k h) (fun _ lt => (a lt).elim)
    exact ⟨x, hx, e, v, u⟩

private theorem small (hn : 0 < n) (hp : ∀ i, 0 < p i) (hD : WGARP D)
    (hw : 0 ≤ w) (A : Finset T) (ha : ∀ t ∈ A, dot p (D.choice t) ≤ w) (hc : A.card ≤ 2) :
    ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ ∀ t ∈ A, passes D p w t x := by
  classical
  rcases show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega with e | e | e
  · obtain ⟨x, hx, eq, _⟩ := fill p w hn hp 0 le_rfl (by simpa using hw)
    exact ⟨x, hx, eq, by simp [Finset.card_eq_zero.mp e]⟩
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp e
    obtain ⟨x, hx, eq, h, _⟩ := pair D p w hn hp hD s s (ha s (by simp)) (ha s (by simp))
    exact ⟨x, hx, eq, by simpa using h⟩
  · obtain ⟨s, t, _, rfl⟩ := Finset.card_eq_two.mp e
    obtain ⟨x, hx, eq, h, k⟩ := pair D p w hn hp hD s t (ha s (by simp)) (ha t (by simp))
    exact ⟨x, hx, eq, by simp [h, k]⟩

/-- Scale a prediction down to the full budget. Scaling back up gives
strict slack even for observations exactly on that earlier budget. -/
private theorem earlier (hp : ∀ i, 0 < p i) (hD : WGARP D)
    (u : ℝ) (hu : 0 ≤ u) (huw : u < w)
    (full : ∀ y (hy : Nonnegative y), dot p y = u → WGARP (D.withPurchase p hp y hy))
    (x : Bundle n) (hx : Nonnegative x) (e : dot p x = w)
    (t : T) (ht : dot p (D.choice t) ≤ u) : passes D p w t x := by
  have hw := hu.trans_lt huw
  let y := (u / w) • x
  have hy : Nonnegative y := smul_nonneg (div_nonneg hu hw.le) hx
  have ey : dot p y = u := by
    change dotProduct p ((u / w) • x) = u
    rw [dotProduct_smul, smul_eq_mul, show dotProduct p x = w from e, div_mul_cancel₀ _ hw.ne']
  have l : y ≤ x := by
    intro i
    exact mul_le_of_le_one_left (hx i) ((div_le_one hw).mpr huw.le)
  have lt := l.lt_of_ne (fun eq => huw.ne (ey.symm.trans ((congrArg (dot p) eq).trans e)))
  have h := (tests D p u hD hp y hy ey).mp (full y hy ey) t ht
  have k := h.1.trans_lt (expenditure_strictlyIncreasing D t lt)
  exact ⟨k.le, fun _ => k⟩

end ObservationCount

open ObservationCount

/-- Each full-to-empty transition requires at least three purchases
strictly above the full budget and weakly below the empty one. -/
theorem three_le_card_of_full_empty [Fintype T] (hn : 0 < n)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 ≤ u) (huw : u < w)
    (full : ∀ x (hx : Nonnegative x), dot p x = u → WGARP (D.withPurchase p hp x hx))
    (empty : ∀ x (hx : Nonnegative x), dot p x = w → ¬ WGARP (D.withPurchase p hp x hx)) :
    3 ≤ (Finset.univ.filter fun t => u < dot p (D.choice t) ∧ dot p (D.choice t) ≤ w).card := by
  by_contra! h
  obtain ⟨x, hx, e, ok⟩ := small D p w hn hp hD (hu.trans huw.le) _
    (fun _ ht => (Finset.mem_filter.mp ht).2.2) (Nat.le_of_lt_succ h)
  apply empty x hx e
  apply (tests D p w hD hp x hx e).mpr
  intro t ht
  rcases le_or_gt (dot p (D.choice t)) u with l | l
  · exact earlier D p w hp hD u hu huw full x hx e t l
  · exact ok t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ht⟩)

/-- At fixed positive prices, the least observation budget sufficient for
every finite pattern with exactly `k` forbidden incomes is `3 * k`. Histories
in the lower bound may have arbitrary positive prices and affordability ties. -/
theorem isLeast_wgarp_observation_count (hn : 3 ≤ n) (p : Bundle n)
    (hp : ∀ i, 0 < p i) (k : ℕ) :
    IsLeast {m : ℕ | ∀ S B : Finset ℝ, (∀ w ∈ S, 0 < w) → B ⊆ S → B.card = k →
      ∃ (I : Type) (_ : Fintype I) (D : Dataset n I), Fintype.card I ≤ m ∧ WGARP D ∧
        ∀ w ∈ S, ∀ (x : Bundle n) (hx : Nonnegative x), dot p x = w →
          (WGARP (D.withPurchase p hp x hx) ↔ w ∉ B)} (3 * k) := by
  classical
  constructor
  · intro S B hS hB hk
    obtain ⟨D, hD, _, _, H⟩ := exists_wgarp_income_pattern_at_prices hn p hp S B hS hB 1
      zero_lt_one
    exact ⟨↥B × Fin 3, inferInstance, D, by simp [hk, Nat.mul_comm], hD, H⟩
  intro m H
  let u (i : ℕ) : ℝ := i + 1 / 2
  let w (i : ℕ) : ℝ := i + 1
  have gap (i : ℕ) : u i < w i := by unfold u w; linarith
  have sep {i j : ℕ} (h : i < j) : w i < u j := by
    have e : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    unfold w u
    linarith
  let R := Finset.range k
  let B := R.image w
  let S := R.image u ∪ B
  have hB : B.card = k := by
    have inj : Function.Injective w := by
      intro i j h
      exact_mod_cast add_right_cancel (show (i : ℝ) + 1 = j + 1 from h)
    rw [show B = R.image w from rfl, Finset.card_image_of_injective _ inj, Finset.card_range]
  have hS : ∀ a ∈ S, 0 < a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      unfold u
      positivity
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      unfold w
      positivity
  have sub : B ⊆ S := Finset.subset_union_right
  obtain ⟨I, hI, D, size, hD, pattern⟩ := H S B hS sub hB
  let A (i : ℕ) := Finset.univ.filter fun t : I =>
    u i < dot p (D.choice t) ∧ dot p (D.choice t) ≤ w i
  have many (i : ℕ) (hi : i ∈ R) : 3 ≤ (A i).card := by
    have hu : u i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem u hi)
    have hw : w i ∈ B := Finset.mem_image_of_mem w hi
    have ok : u i ∉ B := by
      intro h
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
      rcases lt_trichotomy j i with l | rfl | l
      · exact (sep l).ne e
      · exact (gap j).ne' e
      · exact ((gap i).trans ((sep l).trans (gap j))).ne' e
    apply three_le_card_of_full_empty (by omega) D hD p hp (u i) (w i) (hS _ hu).le (gap i)
    · exact fun x hx e => (pattern _ hu x hx e).mpr ok
    · exact fun x hx e good => (pattern _ (sub hw) x hx e).mp good hw
  have disj : (R : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨li, ri⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨lj, rj⟩ := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact (ri.trans_lt (sep h)).not_ge lj.le
    · exact (rj.trans_lt (sep h)).not_ge li.le
  calc
    3 * k = ∑ _i ∈ R, 3 := by simp [R, Nat.mul_comm]
    _ ≤ ∑ i ∈ R, (A i).card := Finset.sum_le_sum many
    _ = (R.biUnion A).card := (Finset.card_biUnion disj).symm
    _ ≤ Fintype.card I := Finset.card_le_univ _
    _ ≤ m := size

/-- If every historical purchase is strictly affordable but no prediction
passes, the sum of historical costs must exceed twice the proposed income. -/
theorem twice_income_lt_sum_of_empty [Fintype T] (hn : 0 < n)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (w : ℝ) (cheap : ∀ t, dot p (D.choice t) < w)
    (empty : ∀ x (hx : Nonnegative x), dot p x = w → ¬ WGARP (D.withPurchase p hp x hx)) :
    2 * w < ∑ t, dot p (D.choice t) := by
  classical
  have escape (y : Bundle n) (hy : Nonnegative y) (cost : dot p y ≤ w)
      (wins : ∀ t, expenditure D t (D.choice t) < expenditure D t y ∨
        (expenditure D t (D.choice t) ≤ expenditure D t y ∧ dot p y < w)) : False := by
    obtain ⟨x, hx, ex, le, lt⟩ := fill p w hn hp y hy cost
    apply empty x hx ex
    apply (tests D p w hD hp x hx ex).mpr
    intro t _
    have h : expenditure D t (D.choice t) < expenditure D t x := by
      rcases wins t with a | ⟨a, b⟩
      · exact a.trans_le ((expenditure_strictlyIncreasing D t).monotone le)
      · exact a.trans_lt (expenditure_strictlyIncreasing D t (lt b))
    exact ⟨h.le, fun _ => h⟩
  -- Otherwise one could spend the slack of purchase s and pass every test.
  have beats (s : T) : ∃ t, expenditure D s (D.choice s) < expenditure D s (D.choice t) := by
    by_contra! h
    apply escape _ (D.choice_nonneg s) (cheap s).le
    intro t
    have k := hD t s
    rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at k
    exact Or.inr ⟨k (h t), cheap s⟩
  by_contra! h
  let y : Bundle n := (1 / 2 : ℝ) • ∑ t, D.choice t
  have value (q : Bundle n) : dot q y = (1 / 2 : ℝ) * ∑ t, dot q (D.choice t) := by
    simp only [y, dot, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  have hy : Nonnegative y := smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Finset.sum_nonneg fun t _ => D.choice_nonneg t)
  apply escape y hy (by rw [value]; linarith)
  intro s
  obtain ⟨t, ht⟩ := beats s
  have ne : s ≠ t := by rintro rfl; exact lt_irrefl _ ht
  have bound : ∑ j ∈ ({s, t} : Finset T), expenditure D s (D.choice j) ≤
      ∑ j, expenditure D s (D.choice j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    unfold expenditure dot dotProduct
    exact Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos s i).le (D.choice_nonneg j i)
  rw [Finset.sum_pair ne] at bound
  left
  have e : expenditure D s y = (1 / 2 : ℝ) * ∑ j, expenditure D s (D.choice j) :=
    value (D.price s)
  linarith

/-- A history of at most three observations cannot exclude two positive
incomes whose ratio is at least three halves. Affordability ties are allowed. -/
theorem income_ratio_of_three_empty [Fintype T] (hn : 0 < n) (size : Fintype.card T ≤ 3)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u)
    (low : ∀ x (hx : Nonnegative x), dot p x = u → ¬ WGARP (D.withPurchase p hp x hx))
    (high : ∀ x (hx : Nonnegative x), dot p x = w → ¬ WGARP (D.withPurchase p hp x hx)) :
    2 * w < 3 * u := by
  classical
  by_contra! h
  have lt : u < w := by linarith
  let A := Finset.univ.filter fun t => dot p (D.choice t) ≤ u
  have le (t : T) : dot p (D.choice t) ≤ u := by
    by_contra! bad
    have sub : A ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, ?_⟩
      intro k
      exact bad.not_ge (Finset.mem_filter.mp (k (Finset.mem_univ t))).2
    have card := Finset.card_lt_card sub
    rw [Finset.card_univ] at card
    obtain ⟨x, hx, e, ok⟩ := small D p u hn hp hD hu.le A
      (fun _ ht => (Finset.mem_filter.mp ht).2) (by omega)
    apply low x hx e
    apply (tests D p u hD hp x hx e).mpr
    exact fun s hs => ok s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have total := twice_income_lt_sum_of_empty hn D hD p hp w (fun t => (le t).trans_lt lt) high
  have bound : ∑ t, dot p (D.choice t) ≤ ∑ _t : T, u :=
    Finset.sum_le_sum fun t _ => le t
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  have c : (Fintype.card T : ℝ) ≤ 3 := by exact_mod_cast size
  exact total.not_ge (bound.trans ((mul_le_mul_of_nonneg_right c hu.le).trans h))

namespace ObservationCount

private def cyclic (d : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 1 else if j = i + 1 then 1 + d else d

private theorem column (d : ℝ) (j : Fin 3) :
    cyclic d 0 j + cyclic d 1 j + cyclic d 2 j = 2 + 2 * d := by
  fin_cases j <;> norm_num [cyclic, show (2 : Fin 3) + 1 = 0 by decide,
    show (1 : Fin 3) + 1 = 2 by decide] <;> ring

end ObservationCount

/-- At any positive prices, three purchases suffice to exclude an entire
closed interval of income ratio below three halves. All smaller incomes
than the left endpoint admit every boundary bundle. -/
theorem exists_wgarp_empty_interval (hn : 3 ≤ n) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) (gap : 2 * w < 3 * u) :
    ∃ D : Dataset n (Fin 3), WGARP D ∧ (∀ i, dot p (D.choice i) = u) ∧
      ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ≤ w →
        (WGARP (D.withPurchase p hp x hx) ↔ dot p x < u) := by
  have hw := hu.trans_le huw
  obtain ⟨d, hd, smallD⟩ := exists_between
    (div_pos (sub_pos.mpr gap) (show 0 < 2 * w by positivity))
  have margin : (2 + 2 * d) * w < 3 * u := by
    linarith [(lt_div_iff₀ (show 0 < 2 * w by positivity)).mp smallD]
  let g : Fin 3 → Fin n := Fin.castLE hn
  have inj : Function.Injective g := by
    intro i j h
    exact Fin.ext (congrArg (fun a : Fin n => a.val) h)
  let f := Function.invFun g
  have hfg : Function.LeftInverse f g := Function.leftInverse_invFun inj
  let D : Dataset n (Fin 3) := {
    price := fun i j => cyclic d i (f j) * p j
    choice := fun i => Pi.single (g i) (u / p (g i))
    price_pos := by
      intro i j
      apply mul_pos _ (hp j)
      unfold cyclic
      split_ifs <;> positivity
    choice_nonneg := by
      intro i j
      simp only [Pi.single_apply]
      split
      · exact (div_pos hu (hp _)).le
      · exact le_rfl }
  have cost (i : Fin 3) : dot p (D.choice i) = u := by
    change dotProduct p (Pi.single (g i) (u / p (g i))) = u
    rw [dotProduct_single, mul_div_cancel₀ _ (hp _).ne']
  have cross (i j : Fin 3) : expenditure D i (D.choice j) = cyclic d i j * u := by
    simp only [expenditure, D, dot, dotProduct_single, hfg j, mul_assoc,
      mul_div_cancel₀ _ (hp _).ne']
  have own (i : Fin 3) : expenditure D i (D.choice i) = u := by simp [cross, cyclic]
  have hD : WGARP D := by
    intro i j
    rw [expenditureGap_eq, expenditureGap_eq, own, own, cross, cross, sub_nonneg, sub_nonpos]
    intro h
    have cases : ∀ a b : Fin 3, a = b ∨ b = a + 1 ∨ a = b + 1 := by decide
    have suc (a b : Fin 3) (ne : a ≠ b) (e : b = a + 1) : u < cyclic d a b * u := by
      unfold cyclic
      split_ifs <;> first | contradiction | linarith [mul_pos hd hu]
    by_cases e : i = j
    · simp [e, cyclic]
    rcases (cases i j).resolve_left e with k | k
    · exact (suc i j e k).le
    · exact ((suc j i (Ne.symm e) k).not_ge h).elim
  refine ⟨D, hD, cost, ?_⟩
  intro x hx ex
  rw [tests D p _ hD hp x hx rfl]
  constructor
  · intro H
    by_contra! h
    have bound (i : Fin 3) : u ≤ expenditure D i x := by
      rw [← own i]
      exact (H i ((cost i).le.trans h)).1
    have total : expenditure D 0 x + expenditure D 1 x + expenditure D 2 x =
        (2 + 2 * d) * dot p x := by
      unfold expenditure dot dotProduct
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [D, ← add_mul, column, mul_assoc]
    have lim := (mul_le_mul_of_nonneg_left ex (show 0 ≤ 2 + 2 * d by positivity)).trans_lt margin
    linarith [bound 0, bound 1, bound 2]
  · intro h i hi
    exact (h.not_ge ((cost i).ge.trans hi)).elim

/-- Three observations can exclude a whole income interval if and only if
its right endpoint is strictly below one and a half times its left endpoint. -/
theorem wgarp_empty_interval_iff (hn : 3 ≤ n) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) :
    (∃ D : Dataset n (Fin 3), WGARP D ∧
      ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
        ¬ WGARP (D.withPurchase p hp x hx)) ↔ 2 * w < 3 * u := by
  constructor
  · rintro ⟨D, hD, H⟩
    apply income_ratio_of_three_empty (by omega) (by simp) D hD p hp u w hu
    · exact fun x hx e => H x hx (by rw [e]; exact ⟨le_rfl, huw⟩)
    · exact fun x hx e => H x hx (by rw [e]; exact ⟨huw, le_rfl⟩)
  · intro gap
    obtain ⟨D, hD, _, H⟩ := exists_wgarp_empty_interval hn p hp u w hu huw gap
    exact ⟨D, hD, fun x hx e ok => e.1.not_gt ((H x hx e.2).mp ok)⟩

namespace ObservationCount

private def twoOf (R : T → T → Prop) (a b c i : T) : Prop :=
  (R i a ∧ R i b) ∨ (R i a ∧ R i c) ∨ (R i b ∧ R i c)

/-- With four columns and no column accepted by every row, one can
retain three columns so each row accepts at least two of them. -/
private theorem selectThree (R : T → T → Prop) (a b c d : T)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (self : ∀ i, R i i) (total : ∀ i j, R i j ∨ R j i)
    (reject : ∀ j, ∃ i, ¬ R i j) :
    (∀ i, twoOf R a b c i) ∨ (∀ i, twoOf R a b d i) ∨
    (∀ i, twoOf R a c d i) ∨ (∀ i, twoOf R b c d i) := by
  have split (P : T → Prop) : (∀ i, P i) ↔ P a ∧ P b ∧ P c ∧ P d := by
    constructor
    · exact fun h => ⟨h a, h b, h c, h d⟩
    · intro h i
      rcases all i with rfl | rfl | rfl | rfl <;> tauto
  have bad (j : T) : ¬ (R a j ∧ R b j ∧ R c j ∧ R d j) :=
    fun h => (reject j).elim fun i hi => hi ((split (fun t => R t j)).mpr h i)
  have facts := And.intro (bad a) (And.intro (bad b) (And.intro (bad c) (bad d)))
  have edges := And.intro (total a b) (And.intro (total a c) (And.intro (total a d)
    (And.intro (total b c) (And.intro (total b d) (total c d)))))
  have loops := And.intro (self a) (And.intro (self b) (And.intro (self c) (self d)))
  rw [split, split, split, split]
  unfold twoOf
  grind only

variable (D : Dataset n T) (p : Bundle n) (hp : ∀ i, 0 < p i)

private def accepts (i j : T) := expenditure D i (D.choice i) ≤ expenditure D i (D.choice j)

private theorem totalAccepts (hD : WGARP D) (i j : T) :
    accepts D i j ∨ accepts D j i := by
  have k := hD j i
  rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at k
  exact (le_total _ _).imp_right k

private theorem rejected (hn : 0 < n) (hD : WGARP D) (v : ℝ)
    (empty : ∀ x (hx : Nonnegative x), dot p x = v → ¬ WGARP (D.withPurchase p hp x hx))
    (j : T) (hj : dot p (D.choice j) < v) :
    ∃ i, dot p (D.choice i) ≤ v ∧ ¬ accepts D i j := by
  by_contra! h
  obtain ⟨x, hx, eq, _, lt⟩ := fill p v hn hp _ (D.choice_nonneg j) hj.le
  apply empty x hx eq
  apply (tests D p v hD hp x hx eq).mpr
  intro i hi
  have l := lt_of_le_of_lt (show expenditure D i (D.choice i) ≤ expenditure D i (D.choice j)
    from h i hi) (expenditure_strictlyIncreasing D i (lt hj))
  exact ⟨l.le, fun _ => l⟩

/-- A half-sum passes strictly whenever two summands meet the historical
bill and the remaining purchase is nonzero. -/
private theorem halfTriple (hn : 0 < n) (hD : WGARP D) (v : ℝ)
    (empty : ∀ x (hx : Nonnegative x), dot p x = v → ¬ WGARP (D.withPurchase p hp x hx))
    (a b c : T) (ha : 0 < dot p (D.choice a)) (hb : 0 < dot p (D.choice b))
    (hc : 0 < dot p (D.choice c))
    (cover : ∀ i, dot p (D.choice i) ≤ v → twoOf (accepts D) a b c i) :
    2 * v < dot p (D.choice a) + dot p (D.choice b) + dot p (D.choice c) := by
  by_contra! h
  let y := (1 / 2 : ℝ) • (D.choice a + D.choice b + D.choice c)
  have val (q : Bundle n) : dot q y =
      (1 / 2 : ℝ) * (dot q (D.choice a) + dot q (D.choice b) + dot q (D.choice c)) := by
    simp only [y, dot, dotProduct_smul, smul_eq_mul, dotProduct_add]
  have hy : Nonnegative y := smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (add_nonneg (add_nonneg (D.choice_nonneg a) (D.choice_nonneg b)) (D.choice_nonneg c))
  obtain ⟨x, hx, eq, le, _⟩ := fill p v hn hp y hy (by rw [val]; linarith)
  apply empty x hx eq
  apply (tests D p v hD hp x hx eq).mpr
  intro i hi
  have pos (j : T) (hj : 0 < dot p (D.choice j)) : 0 < expenditure D i (D.choice j) := by
    have lt : (0 : Bundle n) < D.choice j := lt_of_le_of_ne (D.choice_nonneg j) (by
      intro e
      rw [← e, dot_zero_right] at hj
      exact lt_irrefl _ hj)
    simpa [expenditure] using expenditure_strictlyIncreasing D i lt
  have e : expenditure D i y = (1 / 2 : ℝ) * (expenditure D i (D.choice a) +
      expenditure D i (D.choice b) + expenditure D i (D.choice c)) := val (D.price i)
  have l : expenditure D i (D.choice i) < expenditure D i y := by
    have k := cover i hi
    unfold twoOf accepts at k
    rcases k with ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ <;> linarith [pos a ha, pos b hb, pos c hc]
  have pass := l.trans_le ((expenditure_strictlyIncreasing D i).monotone le)
  exact ⟨pass.le, fun _ => pass⟩

end ObservationCount

private theorem fourStructure [Fintype T] (hn : 0 < n) (size : Fintype.card T ≤ 4)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w)
    (empty : ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
      ¬ WGARP (D.withPurchase p hp x hx)) (wide : 3 * u < 2 * w) :
    ∃ a b c d : T, (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) ∧
      0 < dot p (D.choice a) ∧ dot p (D.choice a) ≤ u ∧
      0 < dot p (D.choice b) ∧ dot p (D.choice b) ≤ u ∧
      0 < dot p (D.choice c) ∧ dot p (D.choice c) ≤ u ∧
      u < dot p (D.choice d) ∧ 2 * w < 2 * u + dot p (D.choice d) ∧
      2 * dot p (D.choice d) ≤ 3 * u := by
  classical
  let v := 3 * u / 2
  have uv : u < v := by unfold v; linarith
  have vw : v < w := by unfold v; linarith
  have fail (z : ℝ) (hz : z ∈ Set.Icc u w) (x : Bundle n) (hx : Nonnegative x)
      (e : dot p x = z) := empty x hx (e.symm ▸ hz : dot p x ∈ Set.Icc u w)
  have low := fail u ⟨le_rfl, huw⟩
  have mid := fail v ⟨uv.le, vw.le⟩
  have high := fail w ⟨huw, le_rfl⟩
  have four : Fintype.card T = 4 := by
    by_contra h
    have k := income_ratio_of_three_empty hn (by omega) D hD p hp u w hu low high
    linarith
  have zero (x : Bundle n) (hx : Nonnegative x) (e : dot p x ≤ 0) : x = 0 := by
    by_contra ne
    have lt := dot_strictlyIncreasing_of_pos hp (hx.lt_of_ne (Ne.symm ne))
    rw [dot_zero_right] at lt
    exact lt.not_ge e
  have full (x : Bundle n) (hx : Nonnegative x) (e : dot p x = 0) :
      WGARP (D.withPurchase p hp x hx) := by
    apply (tests D p 0 hD hp x hx e).mpr
    intro i hi
    unfold passes
    rw [zero _ hx e.le, zero _ (D.choice_nonneg i) hi, dot_zero_right]
    simp
  have many := three_le_card_of_full_empty hn D hD p hp 0 u le_rfl hu full low
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.mp many
  obtain ⟨pa, la⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨pb, lb⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨pc, lc⟩ := (Finset.mem_filter.mp hc).2
  have card : ({a, b, c} : Finset T).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, ab, ac, bc, rfl⟩
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b, c} : Finset T).card < Finset.univ.card by
      rw [card, Finset.card_univ, four]; decide)
  have eq : insert d ({a, b, c} : Finset T) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hd, card, Finset.card_univ, four]
  have all (i : T) : i = a ∨ i = b ∨ i = c ∨ i = d := by
    have h := Finset.mem_univ i
    rw [← eq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    tauto
  have total := totalAccepts D hD
  have self (i : T) : accepts D i i := le_rfl
  have ld : dot p (D.choice d) ≤ v := by
    by_contra! late
    have other (i : T) (hi : dot p (D.choice i) ≤ v) : i = a ∨ i = b ∨ i = c := by
      rcases all i with h | h | h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (late.not_ge hi).elim
    have k := halfTriple D p hp hn hD v mid a b c pa pb pc
    have cover (i : T) (hi : dot p (D.choice i) ≤ v) : twoOf (accepts D) a b c i := by
      have cheap : dot p (D.choice i) < v := by
        rcases other i hi with rfl | rfl | rfl <;> linarith
      obtain ⟨j, hj, no⟩ := rejected D p hp hn hD v mid i cheap
      have yes := (total i j).resolve_right no
      have ii := self i
      have ji := other j hj
      have ij := other i hi
      unfold twoOf
      grind only
    have l := k cover
    unfold v at l
    linarith
  have cheap (i : T) : dot p (D.choice i) < w := by
    rcases all i with rfl | rfl | rfl | rfl <;> linarith
  have pd : 0 < dot p (D.choice d) := by
    by_contra! h
    have k := twice_income_lt_sum_of_empty hn D hD p hp w cheap high
    rw [← eq, Finset.sum_insert hd, Finset.sum_insert (by simp [ab, ac]),
      Finset.sum_pair bc] at k
    linarith
  have reject (j : T) : ∃ i, ¬ accepts D i j := by
    obtain ⟨i, _, h⟩ := rejected D p hp hn hD w high j (cheap j)
    exact ⟨i, h⟩
  have k := halfTriple D p hp hn hD w high
  have bound : 2 * w < 2 * u + dot p (D.choice d) := by
    rcases selectThree (accepts D) a b c d all self total reject with h | h | h | h
    · linarith [k a b c pa pb pc (fun i _ => h i)]
    · linarith [k a b d pa pb pd (fun i _ => h i)]
    · linarith [k a c d pa pc pd (fun i _ => h i)]
    · linarith [k b c d pb pc pd (fun i _ => h i)]
  unfold v at ld
  exact ⟨a, b, c, d, all, pa, la, pb, lb, pc, lc, by linarith, bound, by linarith⟩

/-- Four observations cannot exclude an interval of ratio seven quarters.
Only three tested incomes are needed: the endpoints and three halves of
the lower endpoint (when this lies in the interval). -/
theorem income_ratio_of_four_empty [Fintype T] (hn : 0 < n) (size : Fintype.card T ≤ 4)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w)
    (empty : ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
      ¬ WGARP (D.withPurchase p hp x hx)) : 4 * w < 7 * u := by
  by_contra! wide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, lower, upper⟩ :=
    fourStructure hn size D hD p hp u w hu huw empty (by linarith)
  linarith

namespace ObservationCount

private noncomputable def rates (d : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1, 1 + d, d, d],
    ![d, 1, 1 + d, 2 / 3 + 2 * d],
    ![1 + d, d, 1, 2 / 3 + 2 * d],
    ![1 + d, d, d, 2 / 3 + d]]

private noncomputable def baseRate (d : ℝ) (j : Fin 4) : ℝ := if j = 3 then 2 / 3 + d else 1

private theorem rates_pos {d : ℝ} (hd : 0 < d) (i j : Fin 4) : 0 < rates d i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rates] <;> positivity

private theorem rates_diag (d : ℝ) (i : Fin 4) : rates d i i = baseRate d i := by
  fin_cases i <;> norm_num [rates, baseRate]

private theorem rates_pair {d : ℝ} (hd : 0 < d) (i j : Fin 4) :
    rates d j i ≤ baseRate d i → baseRate d j ≤ rates d i j := by
  intro h
  fin_cases i <;> fin_cases j <;> norm_num [rates, baseRate] at h ⊢ <;> linarith

private theorem early {d : ℝ} (hd : 0 < d) (hu : d < 1 / 6) (j : Fin 4) :
    rates d 0 j + rates d 1 j + rates d 2 j ≤ 2 + 2 * d := by
  fin_cases j <;> norm_num [rates] <;> linarith

private theorem late {d : ℝ} (hd : 0 < d) (j : Fin 4) :
    rates d 0 j + 3 * rates d 1 j + 3 * rates d 3 j ≤ 4 + 10 * d := by
  fin_cases j <;> norm_num [rates] <;> linarith

end ObservationCount

/-- With four or more goods the fourth purchase can arrive just before
the first three stop excluding demand. The resulting history is full below
`u` and empty throughout the prescribed interval. -/
theorem exists_wgarp_four_empty_interval (hn : 4 ≤ n) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) (gap : 4 * w < 7 * u) :
    ∃ D : Dataset n (Fin 4), WGARP D ∧
      ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ≤ w →
        (WGARP (D.withPurchase p hp x hx) ↔ dot p x < u) := by
  have hw := hu.trans_le huw
  obtain ⟨d, hd, h⟩ := exists_between (show (0 : ℝ) < min (1 / 6) ((7 * u - 4 * w) / (10 * w))
    from lt_min (by norm_num) (div_pos (sub_pos.mpr gap) (by positivity)))
  obtain ⟨du, dm⟩ := lt_min_iff.mp h
  have margin : (4 + 10 * d) * w < 7 * u := by
    linarith [(lt_div_iff₀ (show 0 < 10 * w by positivity)).mp dm]
  let g : Fin 4 → Fin n := Fin.castLE hn
  have inj : Function.Injective g := by
    intro i j e
    exact Fin.ext (congrArg (fun a : Fin n => a.val) e)
  let f := Function.invFun g
  have hfg : Function.LeftInverse f g := Function.leftInverse_invFun inj
  have pos (i : Fin 4) : 0 < baseRate d i := rates_diag d i ▸ rates_pos hd i i
  let q (i : Fin 4) := u / baseRate d i
  have qp (i : Fin 4) : 0 < q i := div_pos hu (pos i)
  have bill (i : Fin 4) : baseRate d i * q i = u := mul_div_cancel₀ _ (pos i).ne'
  let D : Dataset n (Fin 4) := {
    price := fun i j => rates d i (f j) * p j
    choice := fun i => Pi.single (g i) (q i / p (g i))
    price_pos := fun i j => mul_pos (rates_pos hd i (f j)) (hp j)
    choice_nonneg := by
      intro i j
      simp only [Pi.single_apply]
      split
      · exact (div_pos (qp i) (hp _)).le
      · exact le_rfl }
  have cost (i : Fin 4) : dot p (D.choice i) = q i := by
    change dotProduct p (Pi.single (g i) (q i / p (g i))) = q i
    rw [dotProduct_single, mul_div_cancel₀ _ (hp _).ne']
  have cross (i j : Fin 4) : expenditure D i (D.choice j) = rates d i j * q j := by
    simp only [expenditure, D, dot, dotProduct_single, hfg j, mul_assoc,
      mul_div_cancel₀ _ (hp _).ne']
  have own (i : Fin 4) : expenditure D i (D.choice i) = u := by
    rw [cross, rates_diag, bill]
  have hD : WGARP D := by
    intro i j
    rw [expenditureGap_eq, expenditureGap_eq, own, own, cross, cross, sub_nonneg, sub_nonpos]
    intro h
    have l := le_of_mul_le_mul_right (h.trans (bill i).ge) (qp i)
    exact (bill j).ge.trans (mul_le_mul_of_nonneg_right (rates_pair hd i j l) (qp j).le)
  refine ⟨D, hD, ?_⟩
  intro x hx ex
  rw [tests D p _ hD hp x hx rfl]
  have cap (a b : ℝ) (i j k : Fin 4) (r : ℝ)
      (hr : ∀ l, rates d i l + a * rates d j l + b * rates d k l ≤ r) :
      expenditure D i x + a * expenditure D j x + b * expenditure D k x ≤ r * dot p x := by
    unfold expenditure dot dotProduct
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    have h := mul_le_mul_of_nonneg_right (hr (f l)) (mul_nonneg (hp l).le (hx l))
    simp only [D, mul_assoc]
    simpa only [add_mul, mul_assoc] using h
  constructor
  · intro H
    by_contra! h
    have bound (i : Fin 4) (hi : q i ≤ dot p x) : u ≤ expenditure D i x := by
      rw [← own i]
      exact (H i ((cost i).le.trans hi)).1
    have first (i : Fin 4) (hi : i ≠ 3) : u ≤ expenditure D i x := by
      apply bound
      simpa [q, baseRate, hi] using h
    have h0 := first 0 (by decide)
    have h1 := first 1 (by decide)
    rcases le_or_gt (q 3) (dot p x) with l | l
    · have lim := (mul_le_mul_of_nonneg_left ex (show 0 ≤ 4 + 10 * d by positivity)).trans_lt margin
      linarith [bound 3 l, cap 3 3 0 1 3 _ (late hd)]
    · have sum := cap 1 1 0 1 2 (2 + 2 * d) (by simpa only [one_mul] using early hd du)
      have e : (2 / 3 + d) * q 3 = u := by simpa [baseRate] using bill 3
      have lim := mul_lt_mul_of_pos_left l (show 0 < 2 + 2 * d by positivity)
      linarith [first 2 (by decide), mul_pos hd (qp 3)]
  · intro h i hi
    rw [cost] at hi
    have le : baseRate d i ≤ 1 := by unfold baseRate; split <;> linarith
    exact (h.not_ge ((bill i).ge.trans ((mul_le_of_le_one_left (qp i).le le).trans hi))).elim

/-- Sharp four-observation cutoff in every dimension at least four. -/
theorem wgarp_four_empty_interval_iff (hn : 4 ≤ n) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) :
    (∃ D : Dataset n (Fin 4), WGARP D ∧
      ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
        ¬ WGARP (D.withPurchase p hp x hx)) ↔ 4 * w < 7 * u := by
  constructor
  · rintro ⟨D, hD, H⟩
    exact income_ratio_of_four_empty (by omega) (by simp) D hD p hp u w hu huw H
  · intro gap
    obtain ⟨D, hD, H⟩ := exists_wgarp_four_empty_interval hn p hp u w hu huw gap
    exact ⟨D, hD, fun x hx e ok => e.1.not_gt ((H x hx e.2).mp ok)⟩

/-- Between the three- and four-observation cutoffs, four observations
are necessary and sufficient, allowing any finite observation type. -/
theorem isLeast_four_empty_interval (hn : 4 ≤ n) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (lo : 3 * u ≤ 2 * w) (hi : 4 * w < 7 * u) :
    IsLeast {m : ℕ | ∃ (I : Type) (_ : Fintype I) (D : Dataset n I),
      Fintype.card I = m ∧ WGARP D ∧
      ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
        ¬ WGARP (D.withPurchase p hp x hx)} 4 := by
  have huw : u ≤ w := by linarith
  constructor
  · obtain ⟨D, hD, H⟩ := (wgarp_four_empty_interval_iff hn p hp u w hu huw).mpr hi
    exact ⟨Fin 4, inferInstance, D, by simp, hD, H⟩
  · rintro m ⟨I, hI, D, size, hD, H⟩
    by_contra! h
    apply lo.not_gt
    apply income_ratio_of_three_empty (by omega) (by omega) D hD p hp u w hu
    · exact fun x hx e => H x hx (by rw [e]; exact ⟨le_rfl, huw⟩)
    · exact fun x hx e => H x hx (by rw [e]; exact ⟨huw, le_rfl⟩)

namespace ObservationCount

-- In three dimensions the fourth purchase can mix the first and third goods.
private noncomputable def mixPrice (d : ℝ) : Fin 4 → Bundle 3 :=
  ![![1, 1 + d, d], ![d, 1, 1 + d], ![1 + d, d, 1], ![1 + 10 * d, d, 1 / 2 + 6 * d]]

private noncomputable def mixSpend (d : ℝ) : Fin 4 → Bundle 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1 / 2 - 6 * d, 0, 1]]

private theorem mixOwn {d : ℝ} (hd : 0 < d) (du : d < 1 / 12) (i : Fin 4) :
    1 ≤ dot (mixPrice d i) (mixSpend d i) := by
  have h := mul_lt_mul_of_pos_left du hd
  fin_cases i <;> norm_num [dot, dotProduct, Fin.sum_univ_three, mixPrice, mixSpend]
  linarith

private theorem mixPair {d : ℝ} (hd : 0 < d) (du : d < 1 / 12) (i j : Fin 4) :
    dot (mixPrice d j) (mixSpend d i) ≤ dot (mixPrice d j) (mixSpend d j) →
      dot (mixPrice d i) (mixSpend d i) ≤ dot (mixPrice d i) (mixSpend d j) := by
  intro h
  have h1 := mul_lt_mul_of_pos_left du hd
  have h2 := mul_pos hd hd
  fin_cases i <;> fin_cases j <;>
    norm_num [dot, dotProduct, Fin.sum_univ_three, mixPrice, mixSpend] at h ⊢ <;> linarith

end ObservationCount

private theorem mixedHistory (p : Bundle 3) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) (gap : 3 * w < 5 * u) :
    ∃ D : Dataset 3 (Fin 4), WGARP D ∧
      (∀ i, u < dot p (D.choice i) → ∃ r : Fin 4 → ℝ, (∀ j, 0 ≤ r j) ∧ r i = 0 ∧
        D.choice i = ∑ j, r j • D.choice j) ∧
      ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ≤ w →
        (WGARP (D.withPurchase p hp x hx) ↔ dot p x < u) := by
  have hw := hu.trans_le huw
  obtain ⟨d, hd, h⟩ := exists_between (show (0 : ℝ) < min (1 / 12) ((5 * u - 3 * w) / (22 * w))
    from lt_min (by norm_num) (div_pos (sub_pos.mpr gap) (by positivity)))
  obtain ⟨du, dm⟩ := lt_min_iff.mp h
  have margin : (3 + 22 * d) * w < 5 * u := by
    linarith [(lt_div_iff₀ (show 0 < 22 * w by positivity)).mp dm]
  have pos (i : Fin 4) (j : Fin 3) : 0 < mixPrice d i j := by
    fin_cases i <;> fin_cases j <;> norm_num [mixPrice] <;> linarith
  have nn (i : Fin 4) (j : Fin 3) : 0 ≤ mixSpend d i j := by
    fin_cases i <;> fin_cases j <;> norm_num [mixSpend]
    linarith
  let D : Dataset 3 (Fin 4) := {
    price := fun i j => mixPrice d i j * p j
    choice := fun i j => (u * mixSpend d i j) / p j
    price_pos := fun i j => mul_pos (pos i j) (hp j)
    choice_nonneg := fun i j => div_nonneg (mul_nonneg hu.le (nn i j)) (hp j).le }
  have cross (i j : Fin 4) :
      expenditure D i (D.choice j) = u * dot (mixPrice d i) (mixSpend d j) := by
    unfold expenditure dot dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [D, mul_assoc, mul_div_cancel₀ _ (hp l).ne']
    ring
  have hD : WGARP D := by
    intro i j
    rw [expenditureGap_eq, expenditureGap_eq, cross, cross, cross, cross, sub_nonneg, sub_nonpos]
    intro h
    exact mul_le_mul_of_nonneg_left (mixPair hd du i j (le_of_mul_le_mul_left h hu)) hu.le
  let v := (3 / 2 - 6 * d) * u
  have cost (i : Fin 4) : dot p (D.choice i) = if i = 3 then v else u := by
    have c : dot p (D.choice i) = ∑ l, u * mixSpend d i l := by
      apply Finset.sum_congr rfl
      intro l _
      exact mul_div_cancel₀ _ (hp l).ne'
    rw [c]
    fin_cases i <;> norm_num [Fin.sum_univ_three, mixSpend, v]
    ring
  have uv : u < v := by
    unfold v
    linarith [mul_lt_mul_of_pos_right du hu]
  refine ⟨D, hD, ?_, ?_⟩
  · intro i hi
    rw [cost] at hi
    by_cases e : i = 3
    · subst i
      refine ⟨![1 / 2 - 6 * d, 0, 1, 0], ?_, rfl, ?_⟩
      · intro j
        fin_cases j <;> norm_num
        linarith
      · funext j
        fin_cases j <;>
          simp [Fin.sum_univ_succ, D, mixSpend, smul_eq_mul]
        ring
    · simp [e] at hi
  intro x hx ex
  rw [tests D p _ hD hp x hx rfl]
  have cap (a : ℝ) (k : Fin 4) (r : ℝ)
      (hr : ∀ l, mixPrice d 0 l + a * mixPrice d 1 l + a * mixPrice d k l ≤ r) :
      expenditure D 0 x + a * expenditure D 1 x + a * expenditure D k x ≤ r * dot p x := by
    unfold expenditure dot dotProduct
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    have h := mul_le_mul_of_nonneg_right (hr l) (mul_nonneg (hp l).le (hx l))
    simp only [D, mul_assoc]
    simpa only [add_mul, mul_assoc] using h
  constructor
  · intro H
    by_contra! h
    have bound (i : Fin 4) (hi : dot p (D.choice i) ≤ dot p x) : u ≤ expenditure D i x := by
      apply le_trans _ (H i hi).1
      rw [cross]
      exact le_mul_of_one_le_right hu.le (mixOwn hd du i)
    have first (i : Fin 4) (hi : i ≠ 3) : u ≤ expenditure D i x :=
      bound i (by simpa [cost, hi] using h)
    have h0 := first 0 (by decide)
    have h1 := first 1 (by decide)
    rcases le_or_gt v (dot p x) with l | l
    · have h3 := bound 3 (by simpa [cost] using l)
      have sum := cap 2 3 (3 + 22 * d) (by
        intro j
        fin_cases j <;> norm_num [mixPrice] <;> linarith)
      linarith [mul_le_mul_of_nonneg_left ex (show 0 ≤ 3 + 22 * d by positivity)]
    · have sum := cap 1 2 (2 + 2 * d) (by
        intro j
        fin_cases j <;> norm_num [mixPrice] <;> linarith)
      have lim := mul_lt_mul_of_pos_left l (show 0 < 2 + 2 * d by positivity)
      unfold v at lim
      linarith [first 2 (by decide), mul_pos hd hu, mul_pos (mul_pos hd hd) hu]
  · intro h i hi
    rw [cost] at hi
    split at hi <;> linarith

/-- With only three goods, four observations still suffice for every ratio
strictly below five thirds. This is a sufficient condition. -/
theorem exists_wgarp_four_empty_three_goods (p : Bundle 3) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) (gap : 3 * w < 5 * u) :
    ∃ D : Dataset 3 (Fin 4), WGARP D ∧
      ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ≤ w →
        (WGARP (D.withPurchase p hp x hx) ↔ dot p x < u) := by
  obtain ⟨D, hD, _, H⟩ := mixedHistory p hp u w hu huw gap
  exact ⟨D, hD, H⟩

namespace ObservationCount

/-- The two budget tests used to rule out a nonnegative decomposition.
The first bounds the combined weight of the first two purchases. The
second bounds the value of the remaining purchase at the fourth prices. -/
private theorem incompatible {x y z a b c r : ℝ}
    (hy : 0 ≤ y) (hs : x + y + z ≤ 3 / 2)
    (hxy : x + y < 1 / 2) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha : r < a) (he : 2 * a + b + 2 * c ≤ 3 * r) :
    x * a + y * b + z * c < r := by
  have hbc : b ≤ a := by linarith
  have hca : 0 < a - c := by linarith
  linarith [mul_le_mul_of_nonneg_left hbc hy, mul_le_mul_of_nonneg_right hs hc,
    mul_lt_mul_of_pos_right hxy hca]

variable (D : Dataset n T) (p : Bundle n) (hp : ∀ i, 0 < p i)

private theorem escapeThird (hn : 0 < n) (hD : WGARP D) (w : ℝ)
    (empty : ∀ x (hx : Nonnegative x), dot p x = w → ¬ WGARP (D.withPurchase p hp x hx))
    (x : Bundle n) (hx : Nonnegative x) (cost : dot p x ≤ 3 * w)
    (wins : ∀ i, 3 * expenditure D i (D.choice i) < expenditure D i x) : False := by
  have val (q : Bundle n) : dot q ((1 / 3 : ℝ) • x) = (1 / 3 : ℝ) * dot q x :=
    dotProduct_smul _ _ _
  obtain ⟨y, hy, e, l, _⟩ := fill p w hn hp ((1 / 3 : ℝ) • x)
    (smul_nonneg (by norm_num) hx) (by rw [val]; linarith)
  apply empty y hy e
  apply (tests D p w hD hp y hy e).mpr
  intro i _
  have h := (expenditure_strictlyIncreasing D i).monotone l
  unfold expenditure at h
  rw [val] at h
  have k : expenditure D i (D.choice i) < expenditure D i y := by
    change (1 / 3 : ℝ) * expenditure D i x ≤ expenditure D i y at h
    linarith [wins i]
  exact ⟨k.le, fun _ => k⟩

private theorem outside (hn : 0 < n) (hD : WGARP D) (u w : ℝ) (hu : 0 < u)
    (wide : 5 * u ≤ 3 * w)
    (empty : ∀ x (hx : Nonnegative x), dot p x = w → ¬ WGARP (D.withPurchase p hp x hx))
    (a b c d : T) (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (A B C : Bundle n) (ha : D.choice a ≤ A) (hb : D.choice b ≤ B) (hc : D.choice c ≤ C)
    (pa : dot p A = u) (pb : dot p B = u) (pc : dot p C = u)
    (pd : 0 < dot p (D.choice d)) (ld : 2 * dot p (D.choice d) ≤ 3 * u)
    (ab : expenditure D a (D.choice a) < expenditure D a (D.choice b))
    (bc : accepts D b c) (ca : accepts D c a)
    (da : expenditure D d (D.choice d) < expenditure D d (D.choice a))
    (bd : accepts D b d) (cd : accepts D c d)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (eq : D.choice d = x • A + y • B + z • C) : False := by
  have an := (show (0 : Bundle n) ≤ D.choice a from D.choice_nonneg a).trans ha
  have bn := (show (0 : Bundle n) ≤ D.choice b from D.choice_nonneg b).trans hb
  have cn := (show (0 : Bundle n) ≤ D.choice c from D.choice_nonneg c).trans hc
  have dn : (0 : Bundle n) ≤ D.choice d := D.choice_nonneg d
  have pos (i : T) (X : Bundle n) (l : Nonnegative X) (e : 0 < dot p X) :
      0 < expenditure D i X := by
    have k : (0 : Bundle n) < X := lt_of_le_of_ne l (by
      intro h; rw [← h, dot_zero_right] at e; exact lt_irrefl _ e)
    simpa [expenditure] using expenditure_strictlyIncreasing D i k
  have va (i : T) := (expenditure_strictlyIncreasing D i).monotone ha
  have vb (i : T) := (expenditure_strictlyIncreasing D i).monotone hb
  have vc (i : T) := (expenditure_strictlyIncreasing D i).monotone hc
  have ap (i : T) := pos i A an (pa.symm ▸ hu)
  have bp (i : T) := pos i B bn (pb.symm ▸ hu)
  have cp (i : T) := pos i C cn (pc.symm ▸ hu)
  have dp (i : T) := pos i _ dn pd
  have decomp (q : Bundle n) : dot q (D.choice d) = x * dot q A + y * dot q B + z * dot q C := by
    rw [eq]
    simp only [dot, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have val (i : T) : expenditure D i (D.choice d) =
      x * expenditure D i A + y * expenditure D i B + z * expenditure D i C := decomp (D.price i)
  unfold accepts at bc ca bd cd
  have add (i : T) (X Y : Bundle n) : expenditure D i (X + Y) =
      expenditure D i X + expenditure D i Y := dotProduct_add _ _ _
  have hxy : x + y < 1 / 2 := by
    by_contra! big
    apply escapeThird D p hp hn hD w empty (A + B + D.choice d + D.choice d)
      (add_nonneg (add_nonneg (add_nonneg an bn) dn) dn)
    · simp only [dot, dotProduct_add] at pa pb ld ⊢
      linarith
    intro i
    simp only [add]
    rcases all i with rfl | rfl | rfl | rfl
    · have h : 0 ≤ expenditure D i (D.choice i) := by
        unfold expenditure dot dotProduct
        exact Finset.sum_nonneg fun j _ => mul_nonneg (D.price_pos i j).le (D.choice_nonneg i j)
      linarith [va i, vb i, val i, mul_le_mul_of_nonneg_left (va i) hx,
        mul_le_mul_of_nonneg_left (ab.le.trans (vb i)) hy, mul_nonneg hz (cp i).le,
        mul_le_mul_of_nonneg_right big h]
    · linarith [vb i, ap i]
    · linarith [va i, bp i]
    · linarith [va i, bp i]
  have lim : 2 * expenditure D d A + expenditure D d B + 2 * expenditure D d C ≤
      3 * expenditure D d (D.choice d) := by
    by_contra! big
    apply escapeThird D p hp hn hD w empty (A + A + B + C + C)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg an an) bn) cn) cn)
    · simp only [dot, dotProduct_add] at pa pb pc ⊢
      linarith
    intro i
    simp only [add]
    rcases all i with rfl | rfl | rfl | rfl
    · linarith [va i, vb i, cp i]
    · linarith [vb i, vc i, ap i]
    · linarith [vc i, va i, bp i, cp i]
    · linarith
  have hs : x + y + z ≤ 3 / 2 := by
    apply le_of_mul_le_mul_right _ hu
    have e := decomp p
    rw [pa, pb, pc] at e
    linarith
  exact (incompatible hy hs hxy (bp d).le (cp d).le
    (da.trans_le (va d)) lim).ne (val d).symm

end ObservationCount

private theorem cycleStructure (hn : 0 < n)
    (D : Dataset n (Fin 4)) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (wide : 5 * u ≤ 3 * w)
    (empty : ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
      ¬ WGARP (D.withPurchase p hp x hx)) :
    ∃ a b c d, (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ i, i ≠ d → 0 < dot p (D.choice i) ∧ dot p (D.choice i) ≤ u) ∧
      2 * w < 2 * u + dot p (D.choice d) ∧ 2 * dot p (D.choice d) ≤ 3 * u ∧
      expenditure D a (D.choice a) < expenditure D a (D.choice b) ∧
      accepts D b c ∧ accepts D c a ∧
      expenditure D d (D.choice d) < expenditure D d (D.choice a) ∧
      accepts D b d ∧ accepts D c d := by
  classical
  obtain ⟨j, k, l, d, all, pj, lj, pk, lk, pl, ll, ud, lower, upper⟩ :=
    fourStructure hn (by simp) D hD p hp u w hu (by linarith) empty (by linarith)
  let t := (u + dot p (D.choice d)) / 2
  have ut : u < t := by unfold t; linarith
  have td : t < dot p (D.choice d) := by unfold t; linarith
  have dw : dot p (D.choice d) < w := by linarith
  have fail (v : ℝ) (hv : v ∈ Set.Icc u w) (x : Bundle n) (hx : Nonnegative x)
      (e : dot p x = v) := empty x hx (e.symm ▸ hv : dot p x ∈ Set.Icc u w)
  have high := fail w ⟨by linarith, le_rfl⟩
  have cheap (i : Fin 4) (hi : i ≠ d) : 0 < dot p (D.choice i) ∧ dot p (D.choice i) ≤ u := by
    rcases (all i) with rfl | rfl | rfl | e
    · exact ⟨pj, lj⟩
    · exact ⟨pk, lk⟩
    · exact ⟨pl, ll⟩
    · exact (hi e).elim
  have strict (i m : Fin 4) (h : ¬ accepts D m i) :
      expenditure D i (D.choice i) < expenditure D i (D.choice m) := by
    have r := hD m i
    rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at r
    exact lt_of_not_ge fun e => h (r e)
  have reject (i : Fin 4) (hi : i ≠ d) : ∃ m, m ≠ d ∧ ¬ accepts D m i := by
    obtain ⟨m, hm, no⟩ := rejected D p hp hn hD t
      (fail t ⟨ut.le, (td.trans dw).le⟩) i ((cheap i hi).2.trans_lt ut)
    exact ⟨m, fun e => td.not_ge (e ▸ hm), no⟩
  obtain ⟨a, _, no⟩ := rejected D p hp hn hD w high d dw
  have self (i : Fin 4) : accepts D i i := le_rfl
  have ad : a ≠ d := by rintro rfl; exact no (self _)
  obtain ⟨b, bd, na⟩ := reject a ad
  have ab : a ≠ b := by rintro rfl; exact na (self _)
  obtain ⟨c, cd, nb⟩ := reject b bd
  have bc : b ≠ c := by rintro rfl; exact nb (self _)
  have ac : a ≠ c := by
    rintro rfl
    exact nb (strict _ _ na).le
  have eq : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_eq_four.mpr ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩]
    simp
  have cases4 (i : Fin 4) : i = a ∨ i = b ∨ i = c ∨ i = d := by
    have h := Finset.mem_univ i
    rw [← eq] at h
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have ca : accepts D c a := by
    obtain ⟨m, md, nc⟩ := reject c cd
    have h := (strict c m nc).le
    have s := self c
    have h' : accepts D c m := h
    have g := cases4 m
    grind only
  have sab : accepts D a b := (strict _ _ na).le
  have sbc : accepts D b c := (strict _ _ nb).le
  have sda : accepts D d a := (strict _ _ no).le
  have onlyA : ¬ accepts D d b ∧ ¬ accepts D d c := by
    by_contra! bad
    have cover (i : Fin 4) (_ : dot p (D.choice i) ≤ w) : twoOf (accepts D) a b c i := by
      have h := cases4 i
      have s := self i
      unfold twoOf
      grind only
    have bound := halfTriple D p hp hn hD w high a b c
      (cheap a ad).1 (cheap b bd).1 (cheap c cd).1 cover
    linarith [(cheap a ad).2, (cheap b bd).2, (cheap c cd).2]
  exact ⟨a, b, c, d, cases4, ab, ac, ad, bc, bd, cd, cheap, lower, upper,
    strict _ _ na, sbc, ca, strict _ _ no, (strict b d onlyA.1).le, (strict c d onlyA.2).le⟩

/-- Excluding a ratio of at least five thirds forces a late purchase costing
strictly more than four thirds of the initial income. It lies outside the
nonnegative cone of the other purchases, even in higher dimensions. -/
theorem outside_cone_of_five_thirds (hn : 0 < n)
    (D : Dataset n (Fin 4)) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (wide : 5 * u ≤ 3 * w)
    (empty : ∀ (x : Bundle n) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
      ¬ WGARP (D.withPurchase p hp x hx)) :
    ∃ d, 4 * u < 3 * dot p (D.choice d) ∧ 2 * dot p (D.choice d) ≤ 3 * u ∧
      (∀ i, i ≠ d → dot p (D.choice i) ≤ u) ∧
      ∀ r : Fin 4 → ℝ, (∀ i, 0 ≤ r i) → r d = 0 →
        D.choice d ≠ ∑ i, r i • D.choice i := by
  classical
  obtain ⟨a, b, c, d, cases4, ab, ac, ad, bc, bd, cd, cheap, lower, upper,
      sab, sbc, ca, sda, sbd, scd⟩ := cycleStructure hn D hD p hp u w hu wide empty
  have eq : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_eq_four.mpr ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩]
    simp
  have ud : u < dot p (D.choice d) := by linarith
  have high (x : Bundle n) (hx : Nonnegative x) (e : dot p x = w) :=
    empty x hx (by rw [e]; exact ⟨by linarith, le_rfl⟩)
  refine ⟨d, by linarith, upper, fun i hi => (cheap i hi).2, ?_⟩
  intro r hr rd e
  let stretch (i : Fin 4) := u / dot p (D.choice i)
  let X (i : Fin 4) := stretch i • D.choice i
  have dom (i : Fin 4) (hi : i ≠ d) : D.choice i ≤ X i := by
    have m : 1 ≤ stretch i := (one_le_div (cheap i hi).1).mpr (cheap i hi).2
    intro j
    exact le_mul_of_one_le_left (D.choice_nonneg i j) m
  have budget (i : Fin 4) (hi : i ≠ d) : dot p (X i) = u := by
    simp only [dot, X, stretch, dotProduct_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ (cheap i hi).1.ne'
  let weight (i : Fin 4) := r i / stretch i
  have pos (i : Fin 4) (hi : i ≠ d) : 0 < stretch i := div_pos hu (cheap i hi).1
  have nn (i : Fin 4) (hi : i ≠ d) : 0 ≤ weight i := div_nonneg (hr i) (pos i hi).le
  have recover (i : Fin 4) (hi : i ≠ d) : weight i • X i = r i • D.choice i := by
    unfold weight X
    rw [smul_smul, div_mul_cancel₀ _ (pos i hi).ne']
  apply outside D p hp hn hD u w hu wide high a b c d cases4
    (X a) (X b) (X c) (dom a ad) (dom b bd) (dom c cd)
    (budget a ad) (budget b bd) (budget c cd) (hu.trans ud) upper
    sab sbc ca sda sbd scd
    _ _ _ (nn a ad) (nn b bd) (nn c cd)
  rw [recover a ad, recover b bd, recover c cd, e, ← eq]
  simp [ab, ac, ad, bc, bd, cd, rd, add_assoc]

/-- Exact cutoff with three goods when each purchase costing more than
the initial income can be assembled from nonnegative multiples of the
other purchases. This includes a history with one initial purchase
along each coordinate axis. -/
theorem wgarp_empty_interval_in_cone_iff (p : Bundle 3) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) :
    (∃ D : Dataset 3 (Fin 4), WGARP D ∧
      (∀ i, u < dot p (D.choice i) → ∃ r : Fin 4 → ℝ, (∀ j, 0 ≤ r j) ∧ r i = 0 ∧
        D.choice i = ∑ j, r j • D.choice j) ∧
      ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
        ¬ WGARP (D.withPurchase p hp x hx)) ↔ 3 * w < 5 * u := by
  constructor
  · rintro ⟨D, hD, mix, H⟩
    by_contra! wide
    obtain ⟨d, large, _, _, no⟩ := outside_cone_of_five_thirds (by decide : 0 < 3)
      D hD p hp u w hu wide H
    obtain ⟨r, hr, rd, e⟩ := mix d (by linarith)
    exact no r hr rd e
  · intro gap
    obtain ⟨D, hD, mix, H⟩ := mixedHistory p hp u w hu huw gap
    exact ⟨D, hD, mix, fun x hx e ok => e.1.not_gt ((H x hx e.2).mp ok)⟩

namespace ObservationCount

-- If each affordable bill is met, a cheaper bundle can be topped up
-- to pass all tests strictly. The scale k avoids dividing by a zero bill.
private theorem lowerCost (D : Dataset 3 (Fin 4)) (hD : WGARP D)
    (p : Bundle 3) (hp : ∀ i, 0 < p i) (v : ℝ)
    (empty : ∀ x (hx : Nonnegative x), dot p x = v → ¬ WGARP (D.withPurchase p hp x hx))
    (k : ℝ) (x : Bundle 3) (hx : Nonnegative x)
    (passes : ∀ i, dot p (D.choice i) ≤ v →
      k * expenditure D i (D.choice i) ≤ expenditure D i x) (hv : 0 < v) :
    k * v ≤ dot p x := by
  by_contra! bad
  have cost : 0 ≤ dot p x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)
  have hk : 0 < k := pos_of_mul_pos_left (cost.trans_lt bad) hv.le
  have e (q : Bundle 3) : dot q (k⁻¹ • x) = dot q x / k := by
    simp only [dot, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  have l : dot p (k⁻¹ • x) < v := by rw [e, div_lt_iff₀ hk, mul_comm v]; exact bad
  obtain ⟨y, hy, ey, _, lt⟩ := fill p v (by decide) hp _
    (smul_nonneg (inv_pos.mpr hk).le hx) l.le
  apply empty y hy ey
  apply (tests D p v hD hp y hy ey).mpr
  intro i hi
  have le : expenditure D i (D.choice i) ≤ expenditure D i (k⁻¹ • x) := by
    unfold expenditure
    rw [e, le_div_iff₀ hk, mul_comm]
    exact passes i hi
  have h := le.trans_lt (expenditure_strictlyIncreasing D i (lt l))
  exact ⟨h.le, fun _ => h⟩

private theorem witness (p q r x : Bundle 3) (hx : Nonnegative x) (a b c : ℝ)
    (h : c * dot p x < a * dot q x + b * dot r x) :
    ∃ j, c * p j < a * q j + b * r j := by
  by_contra! bad
  apply h.not_ge
  unfold dot dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (bad j) (hx j)

/-- Each purchase requires a different good, distinguished by two price comparisons. -/
private theorem fourRegions (p q r A B C E : Bundle 3)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (ha : Nonnegative A) (hb : Nonnegative B) (hc : Nonnegative C) (he : Nonnegative E)
    (early : ∀ x : Bundle 3, Nonnegative x → 23 * (dot q x + dot r x) ≤ 50 * dot p x)
    (late : ∀ x : Bundle 3, Nonnegative x → 23 * dot q x + 73 * dot r x ≤ 100 * dot p x)
    (qa : 1 ≤ dot q A) (qb : 1 ≤ dot q B) (rb : 1 ≤ dot r B) (rc : 1 ≤ dot r C)
    (pa : dot p A ≤ 1) (pb : dot p B ≤ 1) (pc : dot p C ≤ 1)
    (ra : 6 * dot r A < 1) (qc : 6 * dot q C < 1)
    (pe : 73 < 50 * dot p E) (qe : 20 * dot q E < 3) (re : 73 * dot r E + 27 * dot q E ≤ 77) :
    False := by
  obtain ⟨a, h1⟩ := witness p q r A ha 1 (-1) (83 / 100) (by linarith)
  obtain ⟨b, h2⟩ := witness p q r B hb 1 2 (2999 / 1000) (by linarith)
  obtain ⟨c, h3⟩ := witness p q r C hc (-1) 1 (83 / 100) (by linarith)
  obtain ⟨e, h4⟩ := witness p q r E he (-41) (-35) (-287 / 10) (by linarith)
  have bounds (j : Fin 3) :
      23 * (q j + r j) ≤ 50 * p j ∧ 23 * q j + 73 * r j ≤ 100 * p j := by
    have nn : Nonnegative (Pi.single j (1 : ℝ)) := by
      intro i
      simp only [Pi.single_apply, Pi.zero_apply]
      split <;> norm_num
    simpa only [dot, dotProduct_single, mul_one] using And.intro (early _ nn) (late _ nn)
  let Q (i : Fin 3) := 70 * p i < 100 * q i
  let R (i : Fin 3) := 82 * p i < 100 * r i
  have a1 : Q a := by unfold Q; linarith [hp a, hr a]
  have a2 : ¬ R a := by unfold R; linarith [(bounds a).1, hp a]
  have b1 : Q b := by unfold Q; linarith [(bounds b).2, hp b]
  have b2 : R b := by unfold R; linarith [(bounds b).1, hp b]
  have c1 : ¬ Q c := by unfold Q; linarith [(bounds c).1, hp c]
  have c2 : R c := by unfold R; linarith [hp c, hq c]
  have e1 : ¬ Q e := by unfold Q; linarith [hr e]
  have e2 : ¬ R e := by unfold R; linarith [hp e, hq e]
  have pigeon : ∀ i j k l : Fin 3, i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by decide
  have h := pigeon a b c e
  grind only

end ObservationCount

/-- In three goods four observations cannot exclude an interval of ratio
173/100. The common price bounds at incomes 73u/50 and 173u/100 would
require four distinct goods. -/
theorem income_ratio_of_four_empty_three_goods
    (D : Dataset 3 (Fin 4)) (hD : WGARP D) (p : Bundle 3) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 < u)
    (empty : ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
      ¬ WGARP (D.withPurchase p hp x hx)) : 100 * w < 173 * u := by
  by_contra! wide
  obtain ⟨a, b, c, d, cases4, _, _, ad, _, bd, cd, cheap, lower, upper,
      sab, sbc, ca, sda, sbd, scd⟩ :=
    cycleStructure (by decide) D hD p hp u w hu (by linarith) empty
  let P : Bundle 3 := u⁻¹ • p
  let R (i : Fin 4) : Bundle 3 := (expenditure D i (D.choice i))⁻¹ • D.price i
  have pos (i : Fin 4) : 0 < expenditure D i (D.choice i) := by
    have h : 0 < dot p (D.choice i) := by
      by_cases e : i = d
      · rw [e]; linarith
      · exact (cheap i e).1
    have lt : (0 : Bundle 3) < D.choice i := lt_of_le_of_ne (D.choice_nonneg i) (by
      intro e; rw [← e, dot_zero_right] at h; exact lt_irrefl _ h)
    simpa [expenditure] using expenditure_strictlyIncreasing D i lt
  have evalP (x : Bundle 3) : dot P x = dot p x / u := by
    simp only [P, dot, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  have evalR (i : Fin 4) (x : Bundle 3) : dot (R i) x =
      expenditure D i x / expenditure D i (D.choice i) := by
    simp only [R, expenditure, dot, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  have rp (i : Fin 4) (j : Fin 3) : 0 < R i j := mul_pos (inv_pos.mpr (pos i)) (D.price_pos i j)
  have nn (i : Fin 4) (x : Bundle 3) (hx : Nonnegative x) : 0 ≤ dot (R i) x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (rp i j).le (hx j)
  have own (i : Fin 4) : dot (R i) (D.choice i) = 1 := by
    rw [evalR, div_self (pos i).ne']
  have acc (i j : Fin 4) (h : accepts D i j) : 1 ≤ dot (R i) (D.choice j) := by
    rw [evalR, one_le_div (pos i)]
    exact h
  have small (i : Fin 4) (hi : i ≠ d) : dot P (D.choice i) ≤ 1 := by
    rw [evalP, div_le_one hu]
    exact (cheap i hi).2
  have ld : 73 < 50 * dot P (D.choice d) := by
    rw [evalP, ← mul_div_assoc, lt_div_iff₀ hu]
    linarith
  have ud : 2 * dot P (D.choice d) ≤ 3 := by
    rw [evalP, ← mul_div_assoc, div_le_iff₀ hu]
    linarith
  have rule (v : ℝ) (h1 : 1 ≤ v) (h2 : v * u ≤ w)
      (k : ℝ) (x : Bundle 3) (hx : Nonnegative x)
      (h : ∀ i, dot P (D.choice i) ≤ v → k ≤ dot (R i) x) : k * v ≤ dot P x := by
    rw [evalP, le_div_iff₀ hu, mul_assoc]
    apply lowerCost D hD p hp (v * u) _ k x hx _ (by exact mul_pos (by linarith) hu)
    · intro y hy e
      exact empty y hy (by rw [e]; exact ⟨le_mul_of_one_le_left hu.le h1, h2⟩)
    · intro i hi
      have hh := h i (by rw [evalP, div_le_iff₀ hu]; exact hi)
      rwa [evalR, le_div_iff₀ (pos i)] at hh
  have na : Nonnegative (D.choice a) := D.choice_nonneg a
  have nb : Nonnegative (D.choice b) := D.choice_nonneg b
  have nc : Nonnegative (D.choice c) := D.choice_nonneg c
  have nd : Nonnegative (D.choice d) := D.choice_nonneg d
  have sa := small a ad
  have sb := small b bd
  have sc := small c cd
  have ab := acc a b sab.le
  have bc := acc b c sbc
  have ac := acc c a ca
  have da := acc d a sda.le
  have db := acc b d sbd
  have dc := acc c d scd
  have add (q : Bundle 3) (s t : ℝ) (X Y Z : Bundle 3) :
      dot q (s • X + t • Y + Z) = s * dot q X + t * dot q Y + dot q Z := by
    simp only [dot, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have early (x : Bundle 3) (hx : Nonnegative x) :
      23 * (dot (R a) x + dot (R b) x) ≤ 50 * dot P x := by
    let s := dot (R a) x
    let t := dot (R b) x
    have ns : 0 ≤ s := nn a x hx
    have nt : 0 ≤ t := nn b x hx
    have k := rule (73 / 50) (by norm_num) (by linarith) (s + t)
      (t • D.choice a + s • D.choice c + x)
      (add_nonneg (add_nonneg (smul_nonneg nt na) (smul_nonneg ns nc)) hx)
    have ok : ∀ i, dot P (D.choice i) ≤ 73 / 50 →
        s + t ≤ dot (R i) (t • D.choice a + s • D.choice c + x) := by
      intro i hi
      rw [add]
      rcases cases4 i with e | e | e | e <;> rw [e] at hi ⊢
      · rw [own]; linarith [mul_nonneg ns (nn a _ nc), show s = dot (R a) x from rfl]
      · linarith [mul_nonneg nt (nn b _ na), mul_le_mul_of_nonneg_left bc ns,
          show t = dot (R b) x from rfl]
      · rw [own]; linarith [mul_le_mul_of_nonneg_left ac nt, nn c x hx]
      · linarith
    have m := k ok
    rw [add] at m
    change 23 * (s + t) ≤ _
    linarith [mul_le_mul_of_nonneg_left sa nt, mul_le_mul_of_nonneg_left sc ns]
  have late (x : Bundle 3) (hx : Nonnegative x) :
      23 * dot (R a) x + 73 * dot (R b) x ≤ 100 * dot P x := by
    let s := dot (R a) x
    let t := dot (R b) x
    have ns : 0 ≤ s := nn a x hx
    have nt : 0 ≤ t := nn b x hx
    have k := rule (173 / 100) (by norm_num) (by linarith) (s + t)
      (t • D.choice a + s • D.choice d + x)
      (add_nonneg (add_nonneg (smul_nonneg nt na) (smul_nonneg ns nd)) hx)
    have ok : ∀ i, dot P (D.choice i) ≤ 173 / 100 →
        s + t ≤ dot (R i) (t • D.choice a + s • D.choice d + x) := by
      intro i _
      rw [add]
      rcases cases4 i with e | e | e | e <;> rw [e]
      · rw [own]; linarith [mul_nonneg ns (nn a _ nd), show s = dot (R a) x from rfl]
      · linarith [mul_nonneg nt (nn b _ na), mul_le_mul_of_nonneg_left db ns,
          show t = dot (R b) x from rfl]
      · linarith [mul_le_mul_of_nonneg_left ac nt, mul_le_mul_of_nonneg_left dc ns, nn c x hx]
      · rw [own]; linarith [mul_le_mul_of_nonneg_left da nt, nn d x hx]
    have m := k ok
    rw [add] at m
    change 23 * s + 73 * t ≤ _
    linarith [mul_le_mul_of_nonneg_left sa nt, mul_le_mul_of_nonneg_left ud ns]
  have check (m n k : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
      (ha : k ≤ m + n + 10 * dot (R a) (D.choice d))
      (hb : k ≤ n + 10 * dot (R b) (D.choice d)) (hl : k ≤ m + 10) :
      k * (173 / 100) ≤ m + n + 15 := by
    have e (q : Bundle 3) : dot q (m • D.choice a + n • D.choice b + (10 : ℝ) • D.choice d) =
        m * dot q (D.choice a) + n * dot q (D.choice b) + 10 * dot q (D.choice d) := by
      simp only [dot, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h := rule (173 / 100) (by norm_num) (by linarith) k
      (m • D.choice a + n • D.choice b + (10 : ℝ) • D.choice d)
      (add_nonneg (add_nonneg (smul_nonneg hm na) (smul_nonneg hn nb))
        (smul_nonneg (by norm_num) nd))
    have ok : ∀ i, dot P (D.choice i) ≤ 173 / 100 → k ≤
        dot (R i) (m • D.choice a + n • D.choice b + (10 : ℝ) • D.choice d) := by
      intro i _
      rw [e]
      rcases cases4 i with h | h | h | h <;> rw [h]
      · rw [own]; linarith [mul_le_mul_of_nonneg_left ab hn]
      · rw [own]; linarith [mul_nonneg hm (nn b _ na)]
      · linarith [mul_le_mul_of_nonneg_left ac hm, mul_nonneg hn (nn c _ nb)]
      · rw [own]; linarith [mul_le_mul_of_nonneg_left da hm, mul_nonneg hn (nn d _ nb)]
    have t := h ok
    rw [e] at t
    linarith [mul_le_mul_of_nonneg_left sa hm, mul_le_mul_of_nonneg_left sb hn]
  have cycleTest (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (total : m + n = 11)
      (ha : 6 ≤ m + n * dot (R a) (D.choice c))
      (hb : 6 ≤ n + m * dot (R b) (D.choice a)) : False := by
    have e (q : Bundle 3) : dot q (m • D.choice a + n • D.choice c + (5 : ℝ) • D.choice b) =
        m * dot q (D.choice a) + n * dot q (D.choice c) + 5 * dot q (D.choice b) := by
      simp only [dot, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h := rule (73 / 50) (by norm_num) (by linarith) 11
      (m • D.choice a + n • D.choice c + (5 : ℝ) • D.choice b)
      (add_nonneg (add_nonneg (smul_nonneg hm na) (smul_nonneg hn nc))
        (smul_nonneg (by norm_num) nb))
    have ok : ∀ i, dot P (D.choice i) ≤ 73 / 50 → 11 ≤
        dot (R i) (m • D.choice a + n • D.choice c + (5 : ℝ) • D.choice b) := by
      intro i hi
      rw [e]
      rcases cases4 i with l | l | l | l <;> rw [l] at hi ⊢
      · rw [own]; linarith only [ha, ab]
      · rw [own]; linarith only [hb, mul_le_mul_of_nonneg_left bc hn]
      · rw [own]; linarith only [total, mul_le_mul_of_nonneg_left ac hm, nn c _ nb]
      · linarith only [hi, ld]
    have t := h ok
    rw [e] at t
    linarith only [total, t, sb, mul_le_mul_of_nonneg_left sa hm, mul_le_mul_of_nonneg_left sc hn]
  apply fourRegions P (R a) (R b) _ _ _ _ (fun i => mul_pos (inv_pos.mpr hu) (hp i))
    (rp a) (rp b) na nb nc nd early late (own a).ge ab (own b).ge bc sa sb sc
  · by_contra! h
    exact cycleTest 6 5 (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [nn a _ nc]) (by linarith only [h])
  · by_contra! h
    exact cycleTest 5 6 (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h]) (by linarith only [nn b _ na])
  · exact ld
  · by_contra! h
    linarith [check (17 / 2) (17 / 2) (37 / 2) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num)]
  · let s := 10 * dot (R a) (D.choice d)
    let t := 10 * dot (R b) (D.choice d)
    have l : 10 ≤ t := by unfold t; linarith only [db]
    have j : s ≤ 10 := by
      unfold s
      by_contra! h
      linarith [check 8 8 18 (by norm_num) (by norm_num)
        (by linarith) (by linarith) (by norm_num)]
    have h := check (t - s) (10 - s) (10 + t - s) (by linarith only [l, j])
      (by linarith only [j]) (by unfold s; linarith) (by unfold t; linarith) (by linarith)
    unfold s t at h
    linarith only [h]

namespace ObservationCount

-- The three normalized early purchases have separate supporting prices.
private theorem spansThree (p s t r A B C E : Bundle 3)
    (pa : dot p A = 1) (pb : dot p B = 1) (pc : dot p C = 1)
    (sa : 1 ≤ dot s A) (sb : 1 ≤ dot s B) (sc : dot s C < 1)
    (ta : dot t A < 1) (tb : 1 ≤ dot t B) (tc : 1 ≤ dot t C)
    (ra : 1 ≤ dot r A) (rb : dot r B < 1) (rc : 1 ≤ dot r C) :
    ∃ x y z : ℝ, E = x • A + y • B + z • C := by
  let f : Fin 4 → Bundle 3 := ![A, B, C, E]
  have dep : ¬ LinearIndependent ℝ f := by
    intro h
    have bad := h.fintype_card_le_finrank
    simp [Bundle] at bad
  obtain ⟨g, eq, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have eq : g 0 • A + g 1 • B + g 2 • C + g 3 • E = 0 := by
    simpa [Fin.sum_univ_succ, f, ← add_assoc] using eq
  have nz : g 3 ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at eq
    have ev (q : Bundle 3) :
        g 0 * dot q A + g 1 * dot q B + g 2 * dot q C = 0 := by
      simpa only [dot, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero]
        using congrArg (dot q) eq
    have sum := ev p
    rw [pa, pb, pc, mul_one, mul_one, mul_one] at sum
    have same {x y z a b c : ℝ} (l : x + y + z = 0)
        (h : x * a + y * b + z * c = 0) (ha : a < 1) (hb : 1 ≤ b) (hc : 1 ≤ c)
        (hy : 0 ≤ y) (hz : 0 ≤ z) : x = 0 ∧ y = 0 ∧ z = 0 := by
      have hx : 0 ≤ x := by
        by_contra! m
        linarith only [h, l, mul_lt_mul_of_neg_left ha m, mul_le_mul_of_nonneg_left hb hy,
          mul_le_mul_of_nonneg_left hc hz]
      constructor
      · linarith
      constructor <;> linarith
    have zeros (x y z : ℝ) (l : x + y + z = 0)
        (u : x * dot s A + y * dot s B + z * dot s C = 0)
        (v : x * dot t A + y * dot t B + z * dot t C = 0)
        (w : x * dot r A + y * dot r B + z * dot r C = 0)
        (h : (0 ≤ y ∧ 0 ≤ z) ∨ (0 ≤ x ∧ 0 ≤ z) ∨ (0 ≤ x ∧ 0 ≤ y)) :
        x = 0 ∧ y = 0 ∧ z = 0 := by
      rcases h with ⟨b,c⟩ | ⟨a,c⟩ | ⟨a,b⟩
      · exact same l v ta tb tc b c
      · obtain ⟨j,k,m⟩ := same (x := y) (by linarith only [l]) (by linarith only [w]) rb ra rc a c
        exact ⟨k,j,m⟩
      · obtain ⟨j,k,m⟩ := same (x := z) (by linarith only [l]) (by linarith only [u]) sc sa sb a b
        exact ⟨k,m,j⟩
    by_cases h : (0 ≤ g 1 ∧ 0 ≤ g 2) ∨ (0 ≤ g 0 ∧ 0 ≤ g 2) ∨ (0 ≤ g 0 ∧ 0 ≤ g 1)
    · obtain ⟨a,b,c⟩ := zeros _ _ _ sum (ev s) (ev t) (ev r) h
      apply hi
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact e
    · obtain ⟨a,b,c⟩ := zeros (-g 0) (-g 1) (-g 2) (by linarith only [sum])
        (by linarith only [ev s]) (by linarith only [ev t]) (by linarith only [ev r])
        (by grind)
      simp only [neg_eq_zero] at a b c
      apply hi
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact e
  refine ⟨(-g 3)⁻¹ * g 0, (-g 3)⁻¹ * g 1, (-g 3)⁻¹ * g 2, ?_⟩
  rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add,
    eq_neg_of_add_eq_zero_left eq, ← neg_smul, inv_smul_smul₀ (neg_ne_zero.mpr nz)]

-- Separation of C. The slope depends on the cost v of the late purchase.
private theorem separateC {v a b c d e f g h : ℝ}
    (lo : 4 < 3 * v) (hi : 2 * v ≤ 3)
    (sa : 0 ≤ a) (sb : f ≤ b) (sc : 2 * c < 1) (sd : 0 ≤ d)
    (ta : 2 * e < 1) (tb : (2 * v - 2) * f ≤ 1)
    (tc : 1 ≤ g) (td : 2 * h ≤ 3 * v - 2) :
    let L := fun s t : ℝ => 2 * v * t - (4 - 2 * v) * s
    L a e ≤ 3 * v - 2 ∧ L b f ≤ 3 * v - 2 ∧
      3 * v - 2 < L c g ∧ L d h ≤ v * (3 * v - 2) := by
  have hv : 0 < v := by linarith
  have hk : 0 < 4 - 2 * v := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [lo, mul_nonneg hk.le sa, mul_lt_mul_of_pos_left ta hv]
  · linarith only [lo, tb, mul_le_mul_of_nonneg_left sb hk.le]
  · linarith only [mul_lt_mul_of_pos_left sc hk, mul_le_mul_of_nonneg_left tc hv.le]
  · linarith only [mul_nonneg hk.le sd, mul_le_mul_of_nonneg_left td hv.le]

private theorem crossingSigns {x y z v a b c d e f g h i j k l m n o : ℝ}
    (sum : x + y + z = v) (lo : 4 < 3 * v) (hi : 2 * v ≤ 3)
    (sa : 1 ≤ a) (sb : 1 ≤ b) (sc : 2 * c < 1) (sd : d < v) (sd' : 0 ≤ d)
    (ta : 2 * e < 1) (tb : 1 ≤ f) (tc : 1 ≤ g) (td : 2 * h ≤ 3 * v - 2)
    (ra : 1 ≤ i) (rb : 2 * j < 1) (rc : 1 ≤ k) (rd : 1 ≤ l)
    (va : 1 < m) (vb : n ≤ 1) (vc : o ≤ 1)
    (bs : f ≤ b) (bt : (2 * v - 2) * f ≤ 1)
    (S : x * a + y * b + z * c = d) (T : x * e + y * f + z * g = h)
    (R : x * i + y * j + z * k = l) (V : x * m + y * n + z * o = 1)
    (out : 0 ≤ x → 0 ≤ y → 0 ≤ z → False) :
    0 < x ∧ y < 0 ∧ 0 < z ∧ v < l := by
  have hy : y < 0 := by
    by_contra! yy
    rcases le_total 0 x with xx | xx
    · have zz : z < 0 := lt_of_not_ge (out xx yy)
      linarith only [sum, sd, S, mul_le_mul_of_nonneg_left sa xx, mul_le_mul_of_nonneg_left sb yy,
        mul_le_mul_of_nonpos_left (show c ≤ 1 by linarith only [sc]) zz.le]
    rcases le_total 0 z with zz | zz
    · linarith only [sum, hi, td, T, mul_le_mul_of_nonneg_left tb yy,
        mul_le_mul_of_nonneg_left tc zz,
        mul_le_mul_of_nonpos_left (show e ≤ 1 by linarith only [ta]) xx]
    · linarith only [sum, hi, R, rd, xx, zz, mul_le_mul_of_nonpos_left ra xx,
        mul_le_mul_of_nonpos_left rc zz, mul_le_mul_of_nonneg_left rb.le yy]
  have hz : 0 < z := by
    by_contra! zz
    have xx : 0 < x := by linarith only [sum, lo, hy, zz]
    linarith only [V, sum, lo, mul_lt_mul_of_pos_left va xx,
      mul_le_mul_of_nonpos_left vb hy.le, mul_le_mul_of_nonpos_left vc zz]
  have hx : 0 < x := by
    by_contra! xx
    obtain ⟨u,w,q,r⟩ := separateC lo hi (show 0 ≤ a by linarith only [sa]) bs sc sd' ta bt tc td
    have st := congrArg (fun t => (4 - 2 * v) * t) S
    have tt := congrArg (fun t => 2 * v * t) T
    have sv := congrArg (fun t => t * (3 * v - 2)) sum
    linarith only [st, tt, sv, r, mul_le_mul_of_nonpos_left u xx,
      mul_le_mul_of_nonpos_left w hy.le, mul_lt_mul_of_pos_left q hz]
  refine ⟨hx, hy, hz, ?_⟩
  linarith only [sum, R, mul_le_mul_of_nonneg_left ra hx.le, mul_le_mul_of_nonneg_left rc hz.le,
    mul_lt_mul_of_neg_left (show j < 1 by linarith only [rb]) hy]

end ObservationCount

/-- Beyond five thirds the first three purchases and the late purchase
must form a quadrilateral after budget normalization. In cycle order,
the diagonal AC meets BD in both relative interiors. At C's prices the
late purchase costs strictly more than its counterfactual income ratio
times C's own bill. -/
theorem crossing_of_five_thirds (D : Dataset 3 (Fin 4)) (hD : WGARP D)
    (p : Bundle 3) (hp : ∀ i, 0 < p i) (u w : ℝ) (hu : 0 < u) (wide : 5 * u ≤ 3 * w)
    (empty : ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc u w →
      ¬ WGARP (D.withPurchase p hp x hx)) :
    ∃ a b c d, (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) ∧
      (∀ i, i ≠ d → dot p (D.choice i) ≤ u) ∧ 4 * u < 3 * dot p (D.choice d) ∧
      dot p (D.choice d) * expenditure D c (D.choice c) < u * expenditure D c (D.choice d) ∧
      ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        D.choice d + y • D.choice b = x • D.choice a + z • D.choice c := by
  obtain ⟨a, b, c, d, cases4, _, _, ad, _, bd, cd, cheap, lower, upper,
      sab, sbc, ca, sda, sbd, scd⟩ :=
    cycleStructure (by decide) D hD p hp u w hu wide empty
  let P : Bundle 3 := u⁻¹ • p
  let R (i : Fin 4) : Bundle 3 := (expenditure D i (D.choice i))⁻¹ • D.price i
  have pos (i : Fin 4) : 0 < expenditure D i (D.choice i) := by
    have h : 0 < dot p (D.choice i) := by
      by_cases e : i = d
      · rw [e]; linarith
      · exact (cheap i e).1
    have lt : (0 : Bundle 3) < D.choice i := lt_of_le_of_ne (D.choice_nonneg i) (by
      intro e; rw [← e, dot_zero_right] at h; exact lt_irrefl _ h)
    simpa [expenditure] using expenditure_strictlyIncreasing D i lt
  have evalP (x : Bundle 3) : dot P x = dot p x / u := by
    simp only [P, dot, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  have evalR (i : Fin 4) (x : Bundle 3) : dot (R i) x =
      expenditure D i x / expenditure D i (D.choice i) := by
    simp only [R, expenditure, dot, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  have rp (i : Fin 4) (j : Fin 3) : 0 < R i j := mul_pos (inv_pos.mpr (pos i)) (D.price_pos i j)
  have nn (i : Fin 4) (x : Bundle 3) (hx : Nonnegative x) : 0 ≤ dot (R i) x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (rp i j).le (hx j)
  have own (i : Fin 4) : dot (R i) (D.choice i) = 1 := by
    rw [evalR, div_self (pos i).ne']
  have acc (i j : Fin 4) (h : accepts D i j) : 1 ≤ dot (R i) (D.choice j) := by
    rw [evalR, one_le_div (pos i)]
    exact h
  have rule (v : ℝ) (h1 : 1 ≤ v) (h2 : v * u ≤ w)
      (k : ℝ) (x : Bundle 3) (hx : Nonnegative x)
      (h : ∀ i, dot P (D.choice i) ≤ v → k ≤ dot (R i) x) : k * v ≤ dot P x := by
    rw [evalP, le_div_iff₀ hu, mul_assoc]
    apply lowerCost D hD p hp (v * u) _ k x hx _ (by exact mul_pos (by linarith) hu)
    · intro y hy e
      exact empty y hy (by rw [e]; exact ⟨le_mul_of_one_le_left hu.le h1, h2⟩)
    · intro i hi
      have hh := h i (by rw [evalP, div_le_iff₀ hu]; exact hi)
      rwa [evalR, le_div_iff₀ (pos i)] at hh
  let v := dot P (D.choice d)
  have lo : 4 < 3 * v := by
    unfold v
    rw [evalP, ← mul_div_assoc, lt_div_iff₀ hu]
    linarith
  have hi : 2 * v ≤ 3 := by
    unfold v
    rw [evalP, ← mul_div_assoc, div_le_iff₀ hu]
    linarith
  let t (i : Fin 4) := u / dot p (D.choice i)
  let X (i : Fin 4) := t i • D.choice i
  have big (i : Fin 4) (ine : i ≠ d) : 1 ≤ t i :=
    (one_le_div (cheap i ine).1).mpr (cheap i ine).2
  have tp (i : Fin 4) (ine : i ≠ d) : 0 < t i := zero_lt_one.trans_le (big i ine)
  have px (i : Fin 4) (ine : i ≠ d) : dot P (X i) = 1 := by
    rw [evalP]
    simp only [X, t, dot, dotProduct_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ (cheap i ine).1.ne', div_self hu.ne']
  have nx (i : Fin 4) (ine : i ≠ d) : Nonnegative (X i) :=
    smul_nonneg (tp i ine).le (D.choice_nonneg i)
  have ax (i j : Fin 4) (jne : j ≠ d) (h : accepts D i j) : t j ≤ dot (R i) (X j) := by
    have k := mul_le_mul_of_nonneg_left (acc i j h) (tp j jne).le
    simpa only [X, dot, dotProduct_smul, smul_eq_mul, mul_one] using k
  have aa := (big a ad).trans (ax a a ad le_rfl)
  have bb := (big b bd).trans (ax b b bd le_rfl)
  have cc := (big c cd).trans (ax c c cd le_rfl)
  have ab := (big b bd).trans (ax a b bd sab.le)
  have bc := (big c cd).trans (ax b c cd sbc)
  have ac := (big a ad).trans (ax c a ad ca)
  have da := (big a ad).trans (ax d a ad sda.le)
  have da' : 1 < dot (R d) (X a) := by
    have h : 1 < dot (R d) (D.choice a) := by
      rw [evalR, one_lt_div (pos d)]
      exact sda
    change 1 < dot (R d) (t a • D.choice a)
    rw [show dot (R d) (t a • D.choice a) = t a * dot (R d) (D.choice a) from
      dotProduct_smul _ _ _]
    exact h.trans_le (le_mul_of_one_le_left (zero_lt_one.trans h).le (big a ad))
  have db := acc b d sbd
  have dc := acc c d scd
  have na := nx a ad
  have nb := nx b bd
  have nc := nx c cd
  have nd := D.choice_nonneg d
  have pa := px a ad
  have pb := px b bd
  have pc := px c cd
  have pd : dot P (D.choice d) = v := rfl
  have add (q : Bundle 3) (m n k : ℝ) (A B C : Bundle 3) :
      dot q (m • A + n • B + k • C) = m * dot q A + n * dot q B + k * dot q C := by
    simp only [dot, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have early (m n k : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hk : 0 ≤ k)
      (tot : m + n + k = 4)
      (pass : ∀ i, i = a ∨ i = b ∨ i = c →
        3 ≤ m * dot (R i) (X a) + n * dot (R i) (X b) + k * dot (R i) (X c)) : False := by
    have h := rule ((4 / 3 + v) / 2) (by linarith only [lo]) (by
      linarith only [wide, hu, mul_le_mul_of_nonneg_right hi hu.le]) 3
      (m • X a + n • X b + k • X c)
      (add_nonneg (add_nonneg (smul_nonneg hm na) (smul_nonneg hn nb)) (smul_nonneg hk nc))
    have g := h (by
      intro i l
      rw [add]
      apply pass
      rcases cases4 i with e | e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · rw [e, pd] at l
        linarith only [lo,l])
    rw [add, pa, pb, pc] at g
    linarith only [tot, lo, g]
  have ta : 2 * dot (R b) (X a) < 1 := by
    by_contra! h
    apply early 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro i l
    rcases l with e | e | e <;> rw [e]
    · linarith only [aa, ab, nn a _ nc]
    · linarith only [h, bb, bc]
    · linarith only [ac, cc, nn c _ nb]
  have rb : 2 * dot (R c) (X b) < 1 := by
    by_contra! h
    apply early 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro i l
    rcases l with e | e | e <;> rw [e]
    · linarith only [aa, ab, nn a _ nc]
    · linarith only [bb, bc, nn b _ na]
    · linarith only [ac, cc, h]
  have sc : 2 * dot (R a) (X c) < 1 := by
    by_contra! h
    apply early 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro i l
    rcases l with e | e | e <;> rw [e]
    · linarith only [aa, ab, h]
    · linarith only [bb, bc, nn b _ na]
    · linarith only [ac, cc, nn c _ nb]
  have budgetB : 2 * v - 2 ≤ dot P (D.choice b) := by
    by_contra! h
    let r := (2 + dot P (D.choice b) + 2 * v) / 4
    have nonneg : 0 ≤ dot P (D.choice b) := by
      rw [evalP]
      exact (div_pos (cheap b bd).1 hu).le
    have low : 1 ≤ r := by unfold r; linarith only [lo, nonneg]
    have lt : r < v := by unfold r; linarith only [h]
    have g := rule r low (by linarith only [wide, hu, mul_lt_mul_of_pos_right lt hu,
      mul_le_mul_of_nonneg_right hi hu.le]) 2
      ((1 : ℝ) • X a + (1 : ℝ) • D.choice b + (1 : ℝ) • X c)
      (by simpa only [one_smul] using add_nonneg (add_nonneg na (D.choice_nonneg b)) nc)
    have k := g (by
      intro i l
      rw [add]
      rcases cases4 i with e | e | e | e <;> rw [e] at l ⊢
      · linarith only [aa, acc a b sab.le, nn a _ nc]
      · linarith only [own b, bc, nn b _ na]
      · linarith only [ac, cc, nn c _ (D.choice_nonneg b)]
      · linarith only [l, lt, pd])
    rw [add, pa, pc] at k
    unfold r at k
    linarith only [k, h]
  have tb : dot (R b) (X b) = t b := by
    change dot (R b) (t b • D.choice b) = _
    rw [show dot (R b) (t b • D.choice b) = t b * dot (R b) (D.choice b) from
      dotProduct_smul _ _ _, own, mul_one]
  have bt : (2 * v - 2) * dot (R b) (X b) ≤ 1 := by
    rw [tb]
    have h := mul_le_mul_of_nonneg_right budgetB (tp b bd).le
    rw [evalP] at h
    unfold t at h ⊢
    rwa [div_mul_div_cancel₀ hu.ne', div_self (cheap b bd).1.ne'] at h
  have late := rule (5 / 3) (by norm_num) (by linarith only [wide])
  have vd : dot (R d) (X b) + dot (R d) (X c) ≤ 1 := by
    by_contra! h
    have g := late 2 ((1 : ℝ) • X a + (1 : ℝ) • X b + (1 : ℝ) • X c)
      (by simpa only [one_smul] using add_nonneg (add_nonneg na nb) nc)
    have k := g (by
      intro i _
      rw [add]
      rcases cases4 i with e | e | e | e <;> rw [e]
      · linarith only [aa, ab, nn a _ nc]
      · linarith only [bb, bc, nn b _ na]
      · linarith only [ac, cc, nn c _ nb]
      · linarith only [da, h])
    rw [add, pa, pb, pc] at k
    norm_num at k
  have sd : dot (R a) (D.choice d) < v := by
    by_contra! h
    have g := late 4 ((1 : ℝ) • X a + (1 : ℝ) • X b + (3 : ℝ) • D.choice d)
      (add_nonneg (add_nonneg (smul_nonneg (by norm_num) na) (smul_nonneg (by norm_num) nb))
        (smul_nonneg (by norm_num) nd))
    have k := g (by
      intro i _
      rw [add]
      rcases cases4 i with e | e | e | e <;> rw [e]
      · linarith only [aa, ab, h, lo]
      · linarith only [bb, db, nn b _ na]
      · linarith only [ac, dc, nn c _ nb]
      · linarith only [da, own d, nn d _ nb])
    rw [add, pa, pb, pd] at k
    linarith only [k,hi]
  have td : 2 * dot (R b) (D.choice d) ≤ 3 * v - 2 := by
    let m := dot (R b) (D.choice d)
    have hm : 0 ≤ m := nn b _ nd
    have g := late (m + 1) (m • X a + (1 : ℝ) • X b + (1 : ℝ) • D.choice d)
      (add_nonneg (add_nonneg (smul_nonneg hm na) (smul_nonneg (by norm_num) nb))
        (smul_nonneg (by norm_num) nd))
    have k := g (by
      intro i _
      rw [add]
      rcases cases4 i with e | e | e | e <;> rw [e]
      · linarith only [mul_le_mul_of_nonneg_left aa hm, ab, nn a _ nd]
      · linarith only [mul_nonneg hm (nn b _ na), bb, show m = dot (R b) (D.choice d) from rfl]
      · linarith only [mul_le_mul_of_nonneg_left ac hm, dc, nn c _ nb]
      · linarith only [mul_le_mul_of_nonneg_left da hm, own d, nn d _ nb])
    rw [add, pa, pb, pd] at k
    unfold m at k
    linarith only [k]
  obtain ⟨x,y,z,eq⟩ := spansThree P (R a) (R b) (R c) _ _ _ (D.choice d)
    pa pb pc aa ab (by linarith only [sc]) (by linarith only [ta]) bb bc ac
    (by linarith only [rb]) cc
  have ev (q : Bundle 3) : x * dot q (X a) + y * dot q (X b) + z * dot q (X c) =
      dot q (D.choice d) := (add q x y z _ _ _).symm.trans (congrArg (dot q) eq.symm)
  have sum := ev P
  rw [pa, pb, pc, pd, mul_one, mul_one, mul_one] at sum
  have out (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : False := by
    have dom (i : Fin 4) (ine : i ≠ d) : D.choice i ≤ X i :=
      fun j => le_mul_of_one_le_left (D.choice_nonneg i j) (big i ine)
    have cost (i : Fin 4) (ine : i ≠ d) : dot p (X i) = u := by
      have h := px i ine
      rw [evalP, div_eq_iff hu.ne', one_mul] at h
      exact h
    apply outside D p hp (by decide) hD u w hu wide
      (fun l hl e => empty l hl (by rw [e]; exact ⟨by linarith only [hu,wide], le_rfl⟩))
      a b c d cases4 _ _ _ (dom a ad) (dom b bd) (dom c cd)
      (cost a ad) (cost b bd) (cost c cd) (by linarith only [lower,hu,wide]) upper
      sab sbc ca sda sbd scd x y z hx hy hz eq
  have vm := ev (R d)
  rw [own] at vm
  obtain ⟨hx,hy,hz,strict⟩ := crossingSigns sum lo hi aa ab sc sd (nn a _ nd) ta bb bc td
    ac rb cc dc da' (by linarith only [vd, nn d _ nc]) (by linarith only [vd, nn d _ nb])
    (tb.le.trans (ax a b bd sab.le)) bt (ev (R a)) (ev (R b)) (ev (R c)) vm out
  refine ⟨a,b,c,d,cases4,fun i ine => (cheap i ine).2, by linarith only [lower,wide],
    ?_, x * t a, -y * t b, z * t c, mul_pos hx (tp a ad), mul_pos (neg_pos.mpr hy) (tp b bd),
    mul_pos hz (tp c cd), ?_⟩
  · unfold v at strict
    rw [evalP, evalR, div_lt_div_iff₀ hu (pos c)] at strict
    exact strict.trans_eq (mul_comm _ _)
  · rw [mul_smul, mul_smul, mul_smul, neg_smul]
    change D.choice d + -(y • X b) = x • X a + z • X c
    rw [eq]
    abel

end MathEconLib.RevealedPreference
