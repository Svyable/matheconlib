/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.PricePattern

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
      simp only [Pi.single_apply, Pi.zero_apply]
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

end MathEconLib.RevealedPreference
