/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Posterior information gain for a two-action menu

If only two actions are relevant, Brier information loss controls decision
value through the centered payoff contrast, not through alphabet cardinality.
-/

open scoped BigOperators

namespace BinaryMenuGain

variable {J I : Type*} [Fintype J] [Fintype I]

/-- A switch between two actions changes the gain by at most the favorable
part of the change in their payoff contrast. -/
theorem hinge_increment_le (a b : ℝ) :
    max 0 (a + b) - max 0 a ≤ max 0 b := by
  apply sub_le_iff_le_add.mpr
  apply max_le
  · linarith [le_max_left (0 : ℝ) a, le_max_left (0 : ℝ) b]
  · linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b]

private theorem weighted_sq_le (w z : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) :
    (∑ j, w j * z j)^2 ≤ ∑ j, w j * z j^2 := by
  let m := ∑ j, w j * z j
  have h (j : J) :
      w j * (z j - m)^2 = w j * z j^2 - 2*m*(w j*z j) + w j * m^2 := by ring
  have hv : ∑ j, w j * (z j - m)^2 = (∑ j, w j*z j^2) - m^2 := by
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw₁, one_mul]
    change (∑ j, w j*z j^2) - 2*m*m + m^2 = _
    ring
  change m^2 ≤ _
  rw [← sub_nonneg, ← hv]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)

/-- One garbling cell, expressed in terms of posterior deviations. The gain
is the average of the fine two-action values minus the coarse value;
the affine baseline action cancels by the posterior-mean identity.
Subtract any constant from the payoff contrast without changing the result.
The square form avoids unnecessary square-root positivity hypotheses. -/
theorem gain_sq_le (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (x : J → I → ℝ) (hzero : ∀ j, ∑ i, x j i = 0)
    (hmean : ∀ i, ∑ j, w j * x j i = 0) (d : I → ℝ) (a c : ℝ) :
    4 * (∑ j, w j * (max 0 (a + ∑ i, x j i * d i) - max 0 a))^2 ≤
      (∑ i, (d i - c)^2) * ∑ j, w j * ∑ i, x j i ^ 2 := by
  let b : J → ℝ := fun j => ∑ i, x j i * d i
  let g : ℝ := ∑ j, w j * (max 0 (a + b j) - max 0 a)
  let m : ℝ := ∑ j, w j * |b j|
  have hb : ∑ j, w j * b j = 0 := by
    simp_rw [b, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hmean, zero_mul]
    simp
  have hgNonneg : 0 ≤ g := by
    by_cases ha : 0 ≤ a
    · have hh : ∀ j, b j ≤ max 0 (a+b j) - max 0 a := by
        intro j
        rw [max_eq_right ha]
        linarith [le_max_right (0 : ℝ) (a+b j)]
      rw [← hb]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j) (hw j)
    · have ha' : a ≤ 0 := le_of_not_ge ha
      dsimp [g]
      simp_rw [max_eq_left ha', sub_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (le_max_left _ _)
  have hmax (t : ℝ) : 2 * max 0 t = t + |t| := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht, abs_of_nonneg ht]; ring
    · have h' := lt_of_not_ge ht
      rw [max_eq_left h'.le, abs_of_neg h']; ring
  have hg : 2*g ≤ m := by
    calc
      2*g ≤ 2 * ∑ j, w j * max 0 (b j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (hinge_increment_le a (b j)) (hw j)) (by norm_num)
      _ = m := by
        simp_rw [Finset.mul_sum, mul_left_comm (2 : ℝ), hmax, mul_add,
          Finset.sum_add_distrib, hb, zero_add, m]
  have hsq : 4*g^2 ≤ m^2 := by
    nlinarith [sq_nonneg (m-2*g), mul_nonneg hgNonneg (sub_nonneg.mpr hg)]
  have hJ : m^2 ≤ ∑ j, w j * (b j)^2 := by
    simpa only [sq_abs, m] using weighted_sq_le w (fun j => |b j|) hw hw₁
  have hcenter (j : J) : (∑ i, x j i * (d i - c)) = b j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero, b]
  have hC (j : J) : b j ^ 2 ≤ (∑ i, (d i - c)^2) * ∑ i, x j i^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x j) (fun i => d i - c)
    rw [hcenter, mul_comm] at h
    exact h
  change 4*g^2 ≤ _
  calc
    _ ≤ ∑ j, w j * (b j)^2 := hsq.trans hJ
    _ ≤ ∑ j, w j * ((∑ i, (d i - c)^2) * ∑ i, x j i^2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hC j) (hw j)
    _ = _ := by rw [Finset.mul_sum]; congr 1; ext j; ring

/-- End-to-end finite two-action value comparison in one garbling cell.
The fine and coarse posterior rows are normalized, and the latter is the
conditional mean of the former. Payoffs need not be bounded a priori. -/
theorem posterior_value_gain_sq_le
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (p : J → I → ℝ) (q : I → ℝ) (hp : ∀ j, ∑ i, p j i = 1)
    (hq : ∑ i, q i = 1) (hm : ∀ i, ∑ j, w j * p j i = q i)
    (u v : I → ℝ) (c : ℝ) :
    4 * ((∑ j, w j * max (∑ i, p j i * u i) (∑ i, p j i * v i)) -
      max (∑ i, q i * u i) (∑ i, q i * v i))^2 ≤
      (∑ i, (v i - u i - c)^2) * ∑ j, w j * ∑ i, (p j i - q i)^2 := by
  let x : J → I → ℝ := fun j i => p j i - q i
  let d : I → ℝ := fun i => v i - u i
  let eu (r : I → ℝ) := ∑ i, r i * u i
  let ev (r : I → ℝ) := ∑ i, r i * v i
  let a := ev q - eu q
  have hx (j : J) : ∑ i, x j i = 0 := by simp [x, Finset.sum_sub_distrib, hp, hq]
  have hxmean (i : I) : ∑ j, w j * x j i = 0 := by
    simp [x, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, hw₁]
  have heu : (∑ j, w j * eu (p j)) = eu q := by
    simp_rw [eu, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hm]
  have ha (j : J) : a + (∑ i, x j i * d i) = ev (p j) - eu (p j) := by
    simp_rw [a, ev, eu, x, d, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have split (r s : ℝ) : max r s = r + max 0 (s - r) := by
    by_cases h : r ≤ s
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  have hrewrite :
      (∑ j, w j * max (eu (p j)) (ev (p j))) - max (eu q) (ev q) =
      ∑ j, w j * (max 0 (a + ∑ i, x j i * d i) - max 0 a) := by
    simp_rw [split (eu (p _)) (ev (p _)), split (eu q) (ev q), ha, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, heu, hw₁, one_mul]
    dsimp [a]
    ring
  change 4 * ((∑ j, w j * max (eu (p j)) (ev (p j))) - max (eu q) (ev q))^2 ≤ _
  rw [hrewrite]
  exact gain_sq_le w hw hw₁ x hx hxmean d a c

private noncomputable def testX (j : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then (if j then 1/4 else -1/4) else if i = 1 then (if j then -1/4 else 1/4) else 0
private def testD (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

/-- A third state with positive prior mass is payoff-neutral. A balanced reveal
moves the first two posteriors by 1/4 and attains the payoff-sensitive bound. -/
theorem positive_neutral_state_tight :
    (∀ j, ∑ i, testX j i = 0) ∧
    (∀ i, ∑ j, (1/2 : ℝ) * testX j i = 0) ∧
    (∑ j, (1/2 : ℝ) * max 0 (∑ i, testX j i * testD i)) = 1/4 ∧
    (∑ j, (1/2 : ℝ) * ∑ i, testX j i ^ 2) = 1/8 ∧
    (∑ i, testD i ^ 2) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals have hn : (2 : Fin 3) ≠ 1 := by decide
  all_goals have hz : (2 : Fin 3) ≠ 0 := by decide
  · intro j; cases j <;> norm_num [testX, Fin.sum_univ_three, hn, hz]
  · intro i; fin_cases i <;> norm_num [testX, Fintype.sum_bool]
  · norm_num [testX, testD, Fintype.sum_bool, Fin.sum_univ_three, hn, hz, max_def]
  · norm_num [testX, Fintype.sum_bool, Fin.sum_univ_three, hn, hz]
  · norm_num [testD, Fin.sum_univ_three, hn, hz]

#print axioms gain_sq_le
#print axioms posterior_value_gain_sq_le
#print axioms positive_neutral_state_tight

end BinaryMenuGain
