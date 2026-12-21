/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.BilateralTrade.EqualSeeds
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilateral trade with a fixed supply of public randomness

A separate integer feasibility test for each split of the grid suffices for one
common posted-price lottery. The proof constructs a price at each seed rank.
The endpoint inequalities control misses on either side alone. A linear bound
on ranks controls intervals missed on both sides simultaneously.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Mechanism.BilateralTrade

variable {k m l H : ℕ}

/-- Each split can allocate the l seeds between its two disjoint intervals
without exceeding the total regret cap H on either interval. -/
def SplitBudget (k l H : ℕ) : Prop :=
  ∀ a b : ℕ, a + b = k → ∃ c : ℕ, c ≤ l ∧ (l - c) * a ≤ H ∧ c * b ≤ H

/-- Every feasible mechanism supplies integral witnesses for all splits. -/
theorem EqualSeeds.splitBudget (h : EqualSeeds k m l (·.IsNoDeficit) ((H : ℝ) / l)) :
    SplitBudget k l H := by
  have hl : 0 < l := by obtain ⟨ne, _⟩ := h; exact Nat.pos_of_ne_zero ne.out
  intro a b hab
  obtain ⟨c, hc, lo, hi⟩ := h.split_count a b hab
  rw [div_mul_cancel₀ _ (by positivity), ← Nat.cast_sub hc] at lo
  rw [div_mul_cancel₀ _ (by positivity)] at hi
  exact ⟨c, hc, by exact_mod_cast lo, by exact_mod_cast hi⟩

namespace SplitBudget

private theorem endpoints (h : SplitBudget k l H) {j t b : ℕ} (e : j + t = l + 1)
    (bad : H < (k - b) * j) : b * t ≤ H := by
  have bk : b ≤ k := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (by omega : k ≤ b), zero_mul] at bad
    omega
  obtain ⟨c, _, lo, hi⟩ := h b (k - b) (by omega)
  have cj : c < j := by
    by_contra hn
    exact bad.not_ge ((Nat.mul_le_mul_left _ (by omega : j ≤ c)).trans
      ((Nat.mul_comm _ _).le.trans hi))
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right b (by omega : t ≤ l - c)).trans lo

private theorem slope (h : SplitBudget k l H) {j t : ℕ} (e : j + t = l + 1) :
    (k - 1) * j * t ≤ H * (l + 1) := by
  by_cases ht : t = 0
  · simp [ht]
  let a := H / t + 1
  have small : (a - 1) * t ≤ H := Nat.div_mul_le_self H t
  have large : H < a * t := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ H (by omega : 0 < t)
  have other : (k - a) * j ≤ H := by
    by_contra hn
    exact large.not_ge (h.endpoints e (by omega))
  calc
    _ ≤ (a - 1 + (k - a)) * j * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = (a - 1) * t * j + (k - a) * j * t := by ring
    _ ≤ H * j + H * t := Nat.add_le_add (Nat.mul_le_mul_right _ small)
      (Nat.mul_le_mul_right _ other)
    _ = _ := by rw [← Nat.left_distrib, e]

/-- The upper interior endpoint satisfies both price constraints. -/
theorem exists_price (k l H : ℕ) (i : Fin l) :
    ∃ x : ℕ, (k - x) * (i.val + 1) ≤ H ∧ (i.val + 1) * (k - 1) ≤ x * (l + 1) := by
  refine ⟨k, by simp, ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Price at a seed, chosen as the least tick meeting both rank bounds. -/
def price (k l H : ℕ) (i : Fin l) : ℕ := Nat.find (exists_price k l H i)

private theorem right (h : SplitBudget k l H) {i : Fin l} {b : ℕ}
    (miss : b < price k l H i) :
    b * (l - i.val) ≤ H ∧ (b - 1) * (l + 1) ≤ (i.val + 1) * (k - 1) := by
  let j := i.val + 1
  let t := l - i.val
  have e : j + t = l + 1 := by unfold j t; omega
  have cap := h.slope e
  by_cases bad : H < (k - b) * j
  · refine ⟨h.endpoints e bad, ?_⟩
    change _ ≤ j * (k - 1)
    by_contra hn
    have bk : b ≤ k := by
      by_contra hn'
      rw [Nat.sub_eq_zero_of_le (by omega : k ≤ b), zero_mul] at bad
      omega
    have bp : 1 ≤ b := by
      by_contra hn'
      rw [Nat.sub_eq_zero_of_le (by omega : b ≤ 1), zero_mul] at hn
      omega
    have aux : (k - b) * (l + 1) ≤ (k - 1) * t := by
      rw [← e] at hn ⊢
      rw [show k - 1 = k - b + (b - 1) by omega] at hn ⊢
      linarith
    have u := Nat.mul_le_mul_right j aux
    have v := Nat.mul_lt_mul_of_pos_right bad (Nat.succ_pos l)
    linarith
  · have big : b * (l + 1) < j * (k - 1) := by
      by_contra hn
      exact miss.not_ge (Nat.find_min' (exists_price k l H i)
        ⟨le_of_not_gt bad, le_of_not_gt hn⟩)
    refine ⟨?_, (Nat.mul_le_mul_right _ (Nat.sub_le b 1)).trans big.le⟩
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos l)
    have u := Nat.mul_le_mul_right t big.le
    change b * t * (l + 1) ≤ _
    linarith

private theorem rank (S : Finset (Fin l)) (hs : 0 < S.card)
    (f : Fin l → ℕ) (inj : Function.Injective f) :
    ∃ i ∈ S, S.card ≤ f i + 1 := by
  by_contra hn
  have bound : S.card ≤ (Finset.range (S.card - 1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      apply Finset.mem_range.mpr
      by_contra bad
      exact hn ⟨i, hi, by omega⟩
    · exact inj.injOn
  rw [Finset.card_range] at bound
  omega

private theorem misses (h : SplitBudget k l H) (b s : Fin (k + 2)) (hs : s.val ≤ b.val) :
    (Finset.univ.filter (fun i : Fin l ↦
      ¬ (s.val ≤ price k l H i ∧ price k l H i ≤ b.val))).card * (b.val - s.val) ≤ H := by
  let A := Finset.univ.filter (fun i : Fin l ↦ price k l H i < s.val)
  let B := Finset.univ.filter (fun i : Fin l ↦ b.val < price k l H i)
  have sub : (Finset.univ.filter (fun i : Fin l ↦
      ¬ (s.val ≤ price k l H i ∧ price k l H i ≤ b.val))) ⊆ A ∪ B := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  apply (Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans
    (Finset.card_union_le A B))).trans
  have rightBound (hb : 0 < B.card) :
      b.val * B.card ≤ H ∧ (b.val - 1) * (l + 1) ≤ (l + 1 - B.card) * (k - 1) := by
    obtain ⟨i, hi, ri⟩ := rank B hb (fun i ↦ l - 1 - i.val) (by
      intro i j eq
      apply Fin.ext
      dsimp at eq
      omega)
    obtain ⟨lo, hi'⟩ := h.right (Finset.mem_filter.mp hi).2
    exact ⟨(Nat.mul_le_mul_left _ (by omega : B.card ≤ l - i.val)).trans lo,
      hi'.trans (Nat.mul_le_mul_right _ (by omega))⟩
  by_cases ha : A.card = 0
  · rw [ha, zero_add, Nat.mul_comm]
    by_cases hb : B.card = 0
    · simp [hb]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (rightBound (by omega)).1
  obtain ⟨i, hi, ri⟩ := rank A (by omega) Fin.val Fin.val_injective
  have miss : price k l H i < s.val := (Finset.mem_filter.mp hi).2
  have spec : (k - price k l H i) * (i.val + 1) ≤ H ∧
      (i.val + 1) * (k - 1) ≤ price k l H i * (l + 1) := Nat.find_spec (exists_price k l H i)
  by_cases hb : B.card = 0
  · rw [hb, add_zero, Nat.mul_comm]
    exact (Nat.mul_le_mul (by omega) ri).trans spec.1
  have left : A.card * (k - 1) ≤ (s.val - 1) * (l + 1) :=
    (Nat.mul_le_mul_right _ ri).trans (spec.2.trans (Nat.mul_le_mul_right _ (by omega)))
  have rhs := (rightBound (by omega)).2
  have size : A.card + B.card ≤ l := by
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have x : price k l H j < s.val := (Finset.mem_filter.mp hj).2
      have y : b.val < price k l H j := (Finset.mem_filter.mp hj').2
      omega
    rw [← Finset.card_union_of_disjoint dis]
    simpa using Finset.card_le_univ (A ∪ B)
  let t := A.card + B.card
  let j := l + 1 - t
  have e : j + t = l + 1 := by unfold j t; omega
  rw [show l + 1 - B.card = j + A.card by unfold j t; omega,
    show b.val - 1 = b.val - s.val + (s.val - 1) by omega,
    Nat.add_mul, Nat.add_mul] at rhs
  have gap : (b.val - s.val) * (l + 1) ≤ j * (k - 1) := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos l)
  change t * _ * _ ≤ _
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left t gap).trans (by
    rw [Nat.mul_comm t, Nat.mul_comm j]
    exact h.slope e)

private theorem bound [NeZero l] (h : SplitBudget k l H) (hm : 2 ≤ m)
    (θ : Profile (Grid (k + 2))) :
    (FinDist.uniform (α := Fin l)).expect (fun j ↦
      regret θ (((posted m (price k l H j)).comap
        (accept (k + 2) (by omega) (price k l H j))).outcome θ)) ≤
        (H : ℝ) / l := by
  let b := θ true
  let s := θ false
  let d := b.val - s.val
  have eq : ∀ j : Fin l,
      regret θ (((posted m (price k l H j)).comap
        (accept (k + 2) (by omega) (price k l H j))).outcome θ) =
      if ¬ (s.val ≤ price k l H j ∧ price k l H j ≤ b.val) then (d : ℝ) else 0 := by
    intro j
    simp only [regret, totalValue_eq, Bool.false_eq_true, ↓reduceIte, posted_trade,
      show 1 < m by omega, true_and]
    change max ((b.val : ℝ) - s.val) 0 -
      (if s.val ≤ price k l H j ∧ price k l H j ≤ b.val then (b.val : ℝ) - s.val else 0) = _
    by_cases h : s.val ≤ b.val
    · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      unfold d
      rw [Nat.cast_sub h]
      by_cases c : s.val ≤ price k l H j ∧ price k l H j ≤ b.val
      · rw [ite_eq_left c, ite_eq_right (not_not.mpr c), sub_self]
      · rw [ite_eq_right c, ite_eq_left c, sub_zero]
    · have miss : ¬ (s.val ≤ price k l H j ∧ price k l H j ≤ b.val) := by omega
      rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (by omega))), ite_eq_right miss,
        ite_eq_left miss, show d = 0 by unfold d; omega, Nat.cast_zero, sub_zero]
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hs : s.val ≤ b.val
  · unfold d
    exact_mod_cast h.misses b s hs
  · rw [show d = 0 by unfold d; omega, Nat.cast_zero, mul_zero]
    positivity

/-- The same list of balanced posted prices works for all valuation profiles. -/
theorem realize [NeZero l] (h : SplitBudget k l H) (hm : 2 ≤ m) :
    EqualSeeds k m l (·.IsBudgetBalanced) ((H : ℝ) / l) :=
  ⟨inferInstance, fun i ↦ posted m (price k l H i),
    fun i ↦ accept _ (by omega) (price k l H i),
    fun _ ↦ ⟨posted_dsic _ _ _, posted_ir _ _ _, posted_balanced _ _⟩, h.bound hm⟩

end SplitBudget

/-- Exact feasibility at every positive seed count and integer total loss cap.
Two messages suffice and allowing surplus does not enlarge the feasible set. -/
theorem seedBudget_iff [NeZero l] (hm : 2 ≤ m) :
    EqualSeeds k m l (·.IsNoDeficit) ((H : ℝ) / l) ↔ SplitBudget k l H :=
  ⟨EqualSeeds.splitBudget, fun h ↦ (h.realize hm).noDeficit⟩

/-- A single split and two complementary ranks certify a lower bound against
arbitrary mechanisms and arbitrary real loss caps. -/
theorem EqualSeeds.rank_bound {r : ℝ} (h : EqualSeeds k m l (·.IsNoDeficit) r)
    (a b j t : ℕ) (hab : a + b = k) (e : j + t = l + 1) :
    (↑(min (t * a) (j * b)) : ℝ) / l ≤ r := by
  have hl : 0 < l := by obtain ⟨ne, _⟩ := h; exact Nat.pos_of_ne_zero ne.out
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < l)).mpr
  obtain ⟨c, hc, lo, hi⟩ := h.split_count a b hab
  rw [← Nat.cast_sub hc, ← Nat.cast_mul] at lo
  rw [← Nat.cast_mul] at hi
  by_cases hj : j ≤ c
  · exact (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.mul_le_mul_right _ hj))).trans hi
  · exact (Nat.cast_le.mpr ((min_le_left _ _).trans
      (Nat.mul_le_mul_right _ (by omega : t ≤ l - c)))).trans lo

/-- Test each split using the largest count allowed by the second interval.
Only one division per interior split is needed. -/
def checkSplits (k l H : ℕ) : Bool :=
  (List.range k).all fun a ↦ decide ((l - H / (k - a)) * a ≤ H)

/-- A finite arithmetic test for the split inequalities. -/
theorem checkSplits_iff : checkSplits k l H = true ↔ SplitBudget k l H := by
  simp only [checkSplits, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro test a b hab
    by_cases hb : b = 0
    · exact ⟨l, le_rfl, by simp, by simp [hb]⟩
    have lo := test a (by omega)
    rw [show k - a = b by omega] at lo
    refine ⟨min l (H / b), min_le_left _ _, ?_, ?_⟩
    · rw [show l - min l (H / b) = l - H / b by omega]
      exact lo
    · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self H b)
  · intro h a ha
    obtain ⟨c, _, lo, hi⟩ := h a (k - a) (by omega)
    have := (Nat.le_div_iff_mul_le (by omega : 0 < k - a)).mpr hi
    exact (Nat.mul_le_mul_right a (by omega : l - H / (k - a) ≤ l - c)).trans lo

/-- The exact minimax total regret with l equiprobable seeds, as a finite
maximum over a grid split a and a seed rank j. Divide by l for expected loss. -/
def seedLoss (k l : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun a ↦ (Finset.range (l + 2)).sup fun j ↦
    min ((l + 1 - j) * a) (j * (k - a))

private theorem loss_feasible (k l : ℕ) : SplitBudget k l (seedLoss k l) := by
  apply checkSplits_iff.mp
  simp only [checkSplits, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro a ha
  let c := seedLoss k l / (k - a)
  by_cases hc : l ≤ c
  · change (l - c) * a ≤ _
    rw [Nat.sub_eq_zero_of_le hc, zero_mul]
    exact Nat.zero_le _
  have big : seedLoss k l < (c + 1) * (k - a) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have bound : min ((l + 1 - (c + 1)) * a) ((c + 1) * (k - a)) ≤ seedLoss k l := by
    unfold seedLoss
    refine le_trans ?_ (Finset.le_sup (b := a) (Finset.mem_range.mpr (by omega)))
    exact Finset.le_sup (f := fun j ↦ min ((l + 1 - j) * a) (j * (k - a)))
      (Finset.mem_range.mpr (show c + 1 < l + 2 by omega))
  change (l - c) * a ≤ _
  rw [show l + 1 - (c + 1) = l - c by omega] at bound
  omega

/-- An exactly balanced binary acceptance rule attains the finite maximum. -/
theorem seedLoss_attained [NeZero l] (hm : 2 ≤ m) :
    EqualSeeds k m l (·.IsBudgetBalanced) ((seedLoss k l : ℝ) / l) :=
  (loss_feasible k l).realize hm

/-- No admissible mechanism improves on the formula, even at a real-valued cap. -/
theorem EqualSeeds.seedLoss_le {r : ℝ} (h : EqualSeeds k m l (·.IsNoDeficit) r) :
    (seedLoss k l : ℝ) / l ≤ r := by
  unfold seedLoss
  obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_sup (Finset.range (k + 1))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun a ↦ (Finset.range (l + 2)).sup fun j ↦
      min ((l + 1 - j) * a) (j * (k - a)))
  obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_sup (Finset.range (l + 2))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ min ((l + 1 - j) * a) (j * (k - a)))
  rw [ea, ej]
  rw [Finset.mem_range] at ha hj
  exact h.rank_bound a (k - a) j (l + 1 - j) (by omega) (by omega)

end MathEconLib.Mechanism.BilateralTrade

end
