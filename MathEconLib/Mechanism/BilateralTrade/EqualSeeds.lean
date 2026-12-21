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
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < l)).mp e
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
  exact (Nat.dvd_add_iff_right d').mp (by rw [← Nat.succ_mul]; exact dvd_mul_right _ _)

end MathEconLib.Mechanism.BilateralTrade

end
