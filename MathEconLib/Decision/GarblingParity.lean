/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.MeasurementBasis
public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Sharp parity improvement for affine reconstruction of stochastic rows

Client of the max-volume measurement basis and supportwise common Blackwell
garbling. A fixed kernel with small TV errors on a selected spanning family
has a deterministic error certificate on the remaining rows. The affine
sum-one constraint lowers the worst coefficient amplification by one in
even rank. This is not a claim about the optimal global Blackwell deficiency.
-/

@[expose] public section

open scoped BigOperators
namespace MathEconLib.Decision.GarblingParity

open MathEconLib.Probability

/-- Largest odd integer not exceeding a positive rank. At rank zero the
formula is totalized to one; no coefficient family of rank zero sums to one. -/
def parityFactor (r : ℕ) : ℕ := 2 * ((r - 1) / 2) + 1

variable {K : Type*} [Fintype K]

/-- An affine row with all coordinates bounded by one has an improved l1
bound: r for odd r and r-1 for even positive r. -/
theorem affine_abs_sum_le (c : K → ℝ) (hc : ∀ j, |c j| ≤ 1)
    (hs : ∑ j, c j = 1) :
    ∑ j, |c j| ≤ (parityFactor (Fintype.card K) : ℝ) := by
  classical
  let p := Finset.univ.filter (fun j : K ↦ 0 ≤ c j)
  let n := Finset.univ.filter (fun j : K ↦ ¬ 0 ≤ c j)
  have hcard : p.card + n.card = Fintype.card K := by
    simpa [p, n] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (fun j ↦ 0 ≤ c j))
  have hp : (∑ j, |c j|) + 1 ≤ 2 * (p.card : ℝ) := by
    rw [← hs, ← Finset.sum_add_distrib]
    calc
      (∑ j, (|c j| + c j)) ≤ ∑ j, (if 0 ≤ c j then (2 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : 0 ≤ c j
        · rw [ite_eq_left hj, abs_of_nonneg hj]
          linarith [hc j, abs_of_nonneg hj]
        · rw [ite_eq_right hj, abs_of_neg (lt_of_not_ge hj)]
          linarith
      _ = 2 * (p.card : ℝ) := by
        rw [← Finset.sum_filter]
        simp [p, mul_comm]
  have hn : (∑ j, |c j|) - 1 ≤ 2 * (n.card : ℝ) := by
    rw [← hs, ← Finset.sum_sub_distrib]
    calc
      (∑ j, (|c j| - c j)) ≤ ∑ j, (if ¬ 0 ≤ c j then (2 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : 0 ≤ c j
        · simp [hj, abs_of_nonneg hj]
        · rw [ite_eq_left hj, abs_of_neg (lt_of_not_ge hj)]
          linarith [hc j, abs_of_neg (lt_of_not_ge hj)]
      _ = 2 * (n.card : ℝ) := by
        rw [← Finset.sum_filter]
        simp [n, mul_comm]
  by_cases h : 2 * p.card ≤ parityFactor (Fintype.card K) + 1
  · exact by
      have H : (2 * p.card : ℕ) ≤ parityFactor (Fintype.card K) + 1 := h
      have H' := (Nat.cast_le (α := ℝ)).mpr H
      push_cast at H'
      linarith
  · have H : 2 * n.card + 1 ≤ parityFactor (Fintype.card K) := by
      unfold parityFactor at h ⊢
      omega
    have H' := (Nat.cast_le (α := ℝ)).mpr H
    push_cast at H'
    linarith

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- A real linear representation of a stochastic row automatically sums to one. -/
theorem stochastic_coeff_sum (p : FinDist Y) (P : K → FinDist Y) (c : K → ℝ)
    (h : ∀ y, p.pmf y = ∑ j, c j * (P j).pmf y) :
    ∑ j, c j = 1 := by
  calc
    ∑ j, c j = ∑ j, c j * ∑ y, (P j).pmf y := by simp
    _ = ∑ y, ∑ j, c j * (P j).pmf y := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ y, p.pmf y := by simp_rw [← h]
    _ = 1 := p.sum_one

/-- Composition with one fixed garbling preserves signed row relations. -/
theorem garble_row_relation (p : FinDist Y) (P : K → FinDist Y) (M : Y → FinDist Z)
    (c : K → ℝ) (h : ∀ y, p.pmf y = ∑ j, c j * (P j).pmf y) (z : Z) :
    (FinDist.finMixture p M).pmf z =
      ∑ j, c j * (FinDist.finMixture (P j) M).pmf z := by
  simp only [FinDist.finMixture_pmf, h]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

/-- Signed error transfer plus an exact L1 allowance for an imperfect relation
among the target rows. The kernel is fixed, not reoptimized. -/
theorem tv_basis_bound (p : FinDist Y) (P : K → FinDist Y)
    (q : FinDist Z) (Q : K → FinDist Z) (M : Y → FinDist Z)
    (c : K → ℝ) (h : ∀ y, p.pmf y = ∑ j, c j * (P j).pmf y) :
    q.tv (FinDist.finMixture p M) ≤
      (∑ z, |q.pmf z - ∑ j, c j * (Q j).pmf z|) / 2 +
      ∑ j, |c j| * (Q j).tv (FinDist.finMixture (P j) M) := by
  have he (z : Z) :
      q.pmf z - (FinDist.finMixture p M).pmf z =
        (q.pmf z - ∑ j, c j * (Q j).pmf z) +
          ∑ j, c j * ((Q j).pmf z - (FinDist.finMixture (P j) M).pmf z) := by
    rw [garble_row_relation p P M c h z]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hb (z : Z) :
      |q.pmf z - (FinDist.finMixture p M).pmf z| ≤
        |q.pmf z - ∑ j, c j * (Q j).pmf z| +
          ∑ j, |c j| * |(Q j).pmf z - (FinDist.finMixture (P j) M).pmf z| := by
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add_right
    simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (s := Finset.univ)
      (fun j ↦ c j * ((Q j).pmf z - (FinDist.finMixture (P j) M).pmf z)))
  unfold FinDist.tv
  have H := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) ↦ hb z)
  rw [Finset.sum_add_distrib] at H
  have hswap :
      (∑ z, ∑ j, |c j| * |(Q j).pmf z -
        (FinDist.finMixture (P j) M).pmf z|) =
      ∑ j, |c j| * (∑ z, |(Q j).pmf z -
        (FinDist.finMixture (P j) M).pmf z|) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [hswap] at H
  apply (div_le_div_of_nonneg_right H (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  rw [add_div]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Homogeneous basis errors transfer with the sharp odd rank factor, plus
the measured target-row residual. -/
theorem tv_basis_parity (p : FinDist Y) (P : K → FinDist Y)
    (q : FinDist Z) (Q : K → FinDist Z) (M : Y → FinDist Z)
    (c : K → ℝ) (h : ∀ y, p.pmf y = ∑ j, c j * (P j).pmf y)
    (hc : ∀ j, |c j| ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ j, (Q j).tv (FinDist.finMixture (P j) M) ≤ ε) :
    q.tv (FinDist.finMixture p M) ≤
      (∑ z, |q.pmf z - ∑ j, c j * (Q j).pmf z|) / 2 +
      (parityFactor (Fintype.card K) : ℝ) * ε := by
  have ha := affine_abs_sum_le c hc (stochastic_coeff_sum p P c h)
  apply (tv_basis_bound p P q Q M c h).trans
  apply add_le_add_right
  calc
    ∑ j, |c j| * (Q j).tv (FinDist.finMixture (P j) M) ≤ ∑ j, |c j| * ε :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
    _ = (∑ j, |c j|) * ε := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hε

end MathEconLib.Decision.GarblingParity
