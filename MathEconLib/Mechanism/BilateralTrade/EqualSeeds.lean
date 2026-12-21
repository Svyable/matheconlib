/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.BilateralTrade.RandomPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of equally likely public seeds

Values are fixed before a public draw. A seed may select any deterministic
mechanism, including one already selected by another seed. Thus the size of
the seed space counts equally likely outcomes, not distinct posted prices.
Every draw requires dominance, participation and the specified budget condition.

On a grid with k interior ticks, minimax implementation for odd k requires
a multiple of k seeds. For even k ≥ 4, exactly k − 2 seeds suffice and are
necessary. The lower bounds allow a surplus and the constructions balance exactly.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Mechanism.BilateralTrade

variable {k m l : ℕ}

/-- Equal probabilities over l public seeds and an expected loss cap at each profile. -/
def EqualSeeds (k m l : ℕ) (budget : MathEconLib.Mechanism Bool (Grid m) Bool → Prop)
    (r : ℝ) : Prop :=
  ∃ (_ : NeZero l) (M : Fin l → MathEconLib.Mechanism Bool (Grid m) Bool)
    (σ : Fin l → ∀ i, Grid (k + 2) i → Grid m i),
    (∀ j, (M j).IsDSICWith (pref (k + 2)) (σ j) ∧
      DirectMechanism.IsExPostIR (env (k + 2)) ((M j).comap (σ j)) ∧ budget (M j)) ∧
    ∀ θ, FinDist.uniform.expect (fun j ↦ regret θ (((M j).comap (σ j)).outcome θ)) ≤ r

/-- A balanced implementation also meets the no-deficit condition. -/
theorem EqualSeeds.noDeficit {r : ℝ} (h : EqualSeeds k m l (·.IsBudgetBalanced) r) :
    EqualSeeds k m l (·.IsNoDeficit) r := by
  obtain ⟨hl, M, σ, valid, bound⟩ := h
  exact ⟨hl, M, σ, fun j ↦ ⟨(valid j).1, (valid j).2.1, (valid j).2.2.isNoDeficit⟩, bound⟩

/-- For two disjoint intervals with surpluses a and b, the integer c counts
seeds trading on the left. The right interval misses at least c seeds. -/
theorem EqualSeeds.split_count {r : ℝ} (h : EqualSeeds k m l (·.IsNoDeficit) r)
    (a b : ℕ) (hab : a + b = k) :
    ∃ c : ℕ, c ≤ l ∧ ((l : ℝ) - c) * a ≤ r * l ∧ (c : ℝ) * b ≤ r * l := by
  obtain ⟨hl, M, σ, valid, bound⟩ := h
  let D := fun j ↦ (M j).comap (σ j)
  let x : Profile (Grid (k + 2)) := pair ⟨a, by omega⟩ ⟨0, by omega⟩
  let y : Profile (Grid (k + 2)) := pair ⟨k + 1, by omega⟩ ⟨a + 1, by omega⟩
  let wins := Finset.univ.filter (fun j ↦ (D j).outcome x = true)
  have miss (j : Fin l) (u : (D j).outcome x = true) : (D j).outcome y = false := by
    obtain ⟨ic, ir, nd⟩ := valid j
    cases v : (D j).outcome y with
    | false => rfl
    | true =>
      have no : (D j).IsNoDeficit := fun t ↦ nd (fun i ↦ σ j i (t i))
      have bad : a + 1 ≤ a := cross _ (dsic_comap _ _ ic) ir no u v
      omega
  have gx : (env (k + 2)).totalValue x true = (a : ℝ) := by
    rw [totalValue_eq]
    change (a : ℝ) - ((0 : ℕ) : ℝ) = a
    simp
  have gy : (env (k + 2)).totalValue y true = (b : ℝ) := by
    have e : (k : ℝ) = a + (b : ℝ) := by rw [← hab, Nat.cast_add]
    simp only [totalValue_eq, y, pair, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
    linarith
  have z (t : Profile (Grid (k + 2))) : (env (k + 2)).totalValue t false = 0 := by
    simp only [totalValue_eq, Bool.false_eq_true, ↓reduceIte]
  have cap (t : Profile (Grid (k + 2))) :
      ∑ j, regret t ((D j).outcome t) ≤ r * l := by
    have e := bound t
    rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.card_fin] at e
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl.out) : (0 : ℝ) < l)).mp e
  refine ⟨wins.card, (Finset.card_le_univ _).trans_eq (Fintype.card_fin _), ?_, ?_⟩
  · have eq (j : Fin l) : regret x ((D j).outcome x) =
        (a : ℝ) - (if (D j).outcome x = true then (a : ℝ) else 0) := by
      cases e : (D j).outcome x <;>
        simp only [regret, gx, z, max_eq_left (Nat.cast_nonneg _), Bool.false_eq_true, ↓reduceIte]
    have hx := cap x
    simp_rw [eq] at hx
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hx
    rw [sub_mul]
    exact hx
  · have le : (∑ j, if (D j).outcome x = true then (b : ℝ) else 0) ≤ r * l := by
      apply le_trans _ (cap y)
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split
      · rw [regret, miss j (by assumption), gy, z, max_eq_left (Nat.cast_nonneg _), sub_zero]
      · unfold regret
        apply sub_nonneg.mpr
        cases (D j).outcome y
        · exact le_max_right _ _
        · exact le_max_left _ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at le
    exact le

/-- At a maximizing split, both counting inequalities are tight. -/
private theorem tight {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : EqualSeeds (a + b) m l (·.IsNoDeficit) ((a : ℝ) * b / ((a : ℝ) + b))) :
    ∃ c : ℕ, c * (a + b) = a * l := by
  obtain ⟨c, _, lo, hi⟩ := h.split_count a b rfl
  have pos : 0 < (a : ℝ) + b := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ pos] at lo hi
  refine ⟨c, ?_⟩
  apply (Nat.cast_injective (R := ℝ))
  push_cast
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hb : (0 : ℝ) < b)
    linarith
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ha : (0 : ℝ) < a)
    linarith

/-- An odd number of interior ticks divides the number of equiprobable seeds
of every optimal mechanism, even if the mechanism can retain a surplus. -/
theorem EqualSeeds.odd_dvd {a : ℕ} (ha : 0 < a)
    (h : EqualSeeds (2 * a + 1) m l (·.IsNoDeficit) (lotteryValue (2 * a + 1))) :
    2 * a + 1 ∣ l := by
  have q : lotteryValue (2 * a + 1) = (a : ℝ) * (↑(a + 1 : ℕ) : ℝ) /
      ((a : ℝ) + (↑(a + 1 : ℕ) : ℝ)) := by
    unfold lotteryValue
    rw [show (2 * a + 1) / 2 = a by omega, show 2 * a + 1 - a = a + 1 by omega,
      ← Nat.cast_add, show a + (a + 1) = 2 * a + 1 by omega]
  rw [q] at h
  have eq : 2 * a + 1 = a + (a + 1) := by omega
  rw [eq] at h
  obtain ⟨c, hc⟩ := tight ha (Nat.succ_pos a) h
  have d : 2 * a + 1 ∣ a * l := ⟨c, by rw [eq, mul_comm (a + (a + 1)), hc]⟩
  have d' : 2 * a + 1 ∣ 2 * (a * l) := dvd_mul_of_dvd_right d 2
  rw [← mul_assoc] at d'
  exact (Nat.dvd_add_iff_right d').mpr (by rw [← Nat.succ_mul]; exact dvd_mul_right _ _)

private theorem even_value (a : ℕ) :
    lotteryValue (2 * a + 2) = ((a : ℝ) + 1) / 2 := by
  unfold lotteryValue
  rw [show (2 * a + 2) / 2 = a + 1 by omega,
    show 2 * a + 2 - (a + 1) = a + 1 by omega]
  push_cast
  apply (div_eq_iff (by positivity)).mpr
  ring

/-- At the midpoint exactly half the seeds trade on the left. One tick
earlier at least one of these seeds must be absent. -/
theorem EqualSeeds.even_bound {a : ℕ}
    (h : EqualSeeds (2 * a + 2) m l (·.IsNoDeficit) (lotteryValue (2 * a + 2))) :
    2 * a ≤ l := by
  rw [even_value] at h
  have q : ((a : ℝ) + 1) / 2 =
      ((↑(a + 1 : ℕ) : ℝ) * (↑(a + 1 : ℕ) : ℝ)) /
        ((↑(a + 1 : ℕ) : ℝ) + (↑(a + 1 : ℕ) : ℝ)) := by
    push_cast
    symm
    apply (div_eq_iff (by positivity)).mpr
    ring
  have ht := h
  rw [q, show 2 * a + 2 = a + 1 + (a + 1) by omega] at ht
  obtain ⟨c, hc⟩ := tight (Nat.succ_pos a) (Nat.succ_pos a) ht
  have el : 2 * c = l := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
    rw [← hc]
    ring
  obtain ⟨d, _, lo, hi⟩ := h.split_count a (a + 2) (by omega)
  have pos : 0 < l := by obtain ⟨hl, _⟩ := h; exact Nat.pos_of_ne_zero hl.out
  rw [← el, Nat.cast_mul, Nat.cast_ofNat] at lo hi
  have dc : d < c := by
    by_contra bad
    have e := Nat.cast_le (α := ℝ) |>.mpr (show c ≤ d by omega)
    have cp : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_ofNat] at hi
    nlinarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) a)]
  have step : (d : ℝ) + 1 ≤ c := by exact_mod_cast dc
  have ac : a ≤ c := by
    apply (Nat.cast_le (α := ℝ)).mp
    nlinarith [mul_le_mul_of_nonneg_right step (Nat.cast_nonneg (α := ℝ) a)]
  omega

/-- Dropping the two outside prices leaves at most 2a+1−d misses at surplus d. -/
private theorem trimmed_card {a : ℕ} (b s : Fin (2 * a + 2 + 2)) (hs : s.val ≤ b.val) :
    (Finset.univ.filter (fun j : Fin (2 * a) ↦ ¬ (s.val ≤ j.val + 2 ∧ j.val + 2 ≤ b.val))).card ≤
      2 * a + 1 - (b.val - s.val) := by
  let f := fun j : Fin (2 * a) ↦ if j.val + 2 < s.val then j.val
    else j.val - (b.val - s.val - 1)
  rw [← Finset.card_range (2 * a + 1 - (b.val - s.val))]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have miss := (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    unfold f
    split <;> omega
  · intro i hi j hj eq
    have mi := (Finset.mem_filter.mp hi).2
    have mj := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    unfold f at eq
    split_ifs at eq <;> omega

private theorem trimmed_product (a d : ℕ) :
    (↑(2 * a + 1 - d : ℕ) : ℝ) * d ≤ ((a : ℝ) + 1) / 2 * (↑(2 * a : ℕ) : ℝ) := by
  by_cases hd : 2 * a + 1 < d
  · rw [Nat.sub_eq_zero_of_le hd.le, Nat.cast_zero, zero_mul]
    positivity
  rw [Nat.cast_sub (by omega : d ≤ 2 * a + 1)]
  push_cast
  rcases (show d ≤ a ∨ a + 1 ≤ d by omega) with h | h
  · have e : (d : ℝ) ≤ a := Nat.cast_le.mpr h
    nlinarith [sq_nonneg ((d : ℝ) - a)]
  · have e : (a : ℝ) + 1 ≤ d := by exact_mod_cast h
    nlinarith [sq_nonneg ((d : ℝ) - a - 1)]

private theorem trimmed_uniform {a : ℕ} [NeZero (2 * a)] (hm : 2 ≤ m)
    (θ : Profile (Grid (2 * a + 2 + 2))) :
    (FinDist.uniform (α := Fin (2 * a))).expect (fun j ↦
      regret θ (((posted m (j.val + 2)).comap
        (accept (2 * a + 2 + 2) (by omega) (j.val + 2))).outcome θ)) ≤
        lotteryValue (2 * a + 2) := by
  let b := θ true
  let s := θ false
  let d := b.val - s.val
  have eq : ∀ j : Fin (2 * a),
      regret θ (((posted m (j.val + 2)).comap
        (accept (2 * a + 2 + 2) (by omega) (j.val + 2))).outcome θ) =
      if ¬ (s.val ≤ j.val + 2 ∧ j.val + 2 ≤ b.val) then (d : ℝ) else 0 := by
    intro j
    simp only [regret, totalValue_eq, Bool.false_eq_true, ↓reduceIte, posted_trade,
      show 1 < m by omega, true_and]
    change max ((b.val : ℝ) - s.val) 0 -
      (if s.val ≤ j.val + 2 ∧ j.val + 2 ≤ b.val then (b.val : ℝ) - s.val else 0) = _
    by_cases h : s.val ≤ b.val
    · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      unfold d
      rw [Nat.cast_sub h]
      by_cases c : s.val ≤ j.val + 2 ∧ j.val + 2 ≤ b.val
      · rw [ite_eq_left c, ite_eq_right (not_not.mpr c), sub_self]
      · rw [ite_eq_right c, ite_eq_left c, sub_zero]
    · have miss : ¬ (s.val ≤ j.val + 2 ∧ j.val + 2 ≤ b.val) := by omega
      rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (by omega))), ite_eq_right miss,
        ite_eq_left miss, show d = 0 by unfold d; omega, Nat.cast_zero, sub_zero]
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [even_value]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos (2 * a)) : (0 : ℝ) < (↑(2 * a : ℕ) : ℝ))).mpr
  by_cases h : s.val ≤ b.val
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (trimmed_card b s h))
      (Nat.cast_nonneg d)).trans (trimmed_product a d)
  · rw [show d = 0 by unfold d; omega, Nat.cast_zero, mul_zero]
    positivity

/-- Minimality is witnessed by the same exactly balanced binary acceptance rule
even when the competing lotteries may retain an arbitrary surplus. -/
def SeedMinimum (k m q : ℕ) : Prop :=
  EqualSeeds k m q (·.IsBudgetBalanced) (lotteryValue k) ∧
    ∀ l, EqualSeeds k m l (·.IsNoDeficit) (lotteryValue k) → q ≤ l

/-- Odd grids require every interior tick as an equally likely seed. -/
theorem odd_minimum (a : ℕ) (hm : 2 ≤ m) :
    SeedMinimum (2 * a + 1) m (2 * a + 1) := by
  let _ : NeZero (2 * a + 1) := ⟨by omega⟩
  constructor
  · exact ⟨inferInstance, fun j ↦ posted m (j.val + 1),
      fun j ↦ accept _ (by omega) (j.val + 1),
      fun _ ↦ ⟨posted_dsic _ _ _, posted_ir _ _ _, posted_balanced _ _⟩, uniform_bound hm⟩
  · intro l h
    have hl : 0 < l := by obtain ⟨ne, _⟩ := h; exact Nat.pos_of_ne_zero ne.out
    by_cases ha : 0 < a
    · exact Nat.le_of_dvd hl (h.odd_dvd ha)
    · omega

/-- Even grids with at least four interior ticks save exactly two seeds.
The optimal lottery is uniform from price 2 through price 2a+1. -/
theorem even_minimum {a : ℕ} (ha : 0 < a) (hm : 2 ≤ m) :
    SeedMinimum (2 * a + 2) m (2 * a) := by
  let _ : NeZero (2 * a) := ⟨by omega⟩
  exact ⟨⟨inferInstance, fun j ↦ posted m (j.val + 2),
      fun j ↦ accept _ (by omega) (j.val + 2),
      fun _ ↦ ⟨posted_dsic _ _ _, posted_ir _ _ _, posted_balanced _ _⟩, trimmed_uniform hm⟩,
    fun _ h ↦ h.even_bound⟩

/-- The four-value grid needs exactly two equally likely draws. -/
theorem two_minimum (hm : 2 ≤ m) : SeedMinimum 2 m 2 := by
  constructor
  · exact ⟨inferInstance, fun j ↦ posted m (j.val + 1),
      fun j ↦ accept _ (by omega) (j.val + 1),
      fun _ ↦ ⟨posted_dsic _ _ _, posted_ir _ _ _, posted_balanced _ _⟩, uniform_bound hm⟩
  · intro l h
    have hl : 0 < l := by obtain ⟨ne, _⟩ := h; exact Nat.pos_of_ne_zero ne.out
    have q : lotteryValue 2 = ((1 : ℕ) : ℝ) * (↑(1 : ℕ) : ℝ) /
        (((1 : ℕ) : ℝ) + (↑(1 : ℕ) : ℝ)) := by
      unfold lotteryValue
      rw [show 2 / 2 = (1 : ℕ) by decide, show 2 - 1 = (1 : ℕ) by decide, ← Nat.cast_add]
    rw [q] at h
    obtain ⟨c, hc⟩ := tight (by decide : 0 < 1) (by decide : 0 < 1) h
    omega

/-- A bounded number of fair bits cannot attain the optimum on odd interior
grids larger than one. Unused bits can be padded to the same length. -/
theorem fair_bits_impossible {a : ℕ} (ha : 0 < a) (bits : ℕ) :
    ¬ EqualSeeds (2 * a + 1) m (2 ^ bits) (·.IsNoDeficit) (lotteryValue (2 * a + 1)) := by
  intro h
  have d := h.odd_dvd ha
  have aux : ∀ t : ℕ, 2 * a + 1 ∣ 2 ^ t → False := by
    intro t
    induction t with
    | zero =>
      intro e
      have := Nat.le_of_dvd (by decide : 0 < 2 ^ 0) e
      omega
    | succ t ih =>
      intro e
      rw [pow_succ] at e
      have y := dvd_mul_of_dvd_right e a
      rw [show a * (2 ^ t * 2) = 2 * a * 2 ^ t by ring] at y
      apply ih
      apply (Nat.dvd_add_iff_right y).mpr
      rw [← Nat.succ_mul]
      exact dvd_mul_right _ _
  exact aux bits d

end MathEconLib.Mechanism.BilateralTrade

end
