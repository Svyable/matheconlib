/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.MixtureEquality
import Mathlib.Tactic.Linarith

/-!
# Exact contraction over a transition schedule

A stage with zero coefficient makes the terminal bound exact for every starting
pair. Otherwise every stage must saturate its own bound on the two laws that
actually reach it. The separating event may change from one stage to the next.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

private theorem sharp_product (d q : ℕ → ℝ) (n : ℕ) (hd : ∀ i, 0 ≤ d i)
    (hq : ∀ i, 0 ≤ q i) (h : ∀ i < n, d (i + 1) ≤ q i * d i) :
    d n ≤ (∏ i ∈ Finset.range n, q i) * d 0 ∧
    (d n = (∏ i ∈ Finset.range n, q i) * d 0 ↔
      (∏ i ∈ Finset.range n, q i) = 0 ∨ ∀ i < n, d (i + 1) = q i * d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hb, he⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    rw [Finset.prod_range_succ]
    simp only [mul_comm (∏ i ∈ Finset.range n, q i) (q n), mul_assoc]
    have hs := h n (Nat.lt_succ_self n)
    have ht := mul_le_mul_of_nonneg_left hb (hq n)
    have hu := hs.trans ht
    refine ⟨hu, ?_⟩
    by_cases hz : q n * (∏ i ∈ Finset.range n, q i) = 0
    · have hzero : d (n + 1) = 0 := by
        rw [← mul_assoc, hz, zero_mul] at hu
        exact le_antisymm hu (hd _)
      rw [← mul_assoc, hz, zero_mul, hzero]
      simp
    have hn := (mul_ne_zero_iff.mp hz)
    constructor
    · intro hfinal
      have hlast := le_antisymm hs (ht.trans hfinal.ge)
      have hprev := mul_left_cancel₀ hn.1 (hlast.symm.trans hfinal)
      have hall := (he.mp hprev).resolve_left hn.2
      right
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact hlast
      · exact hall i hlt
    · intro hx
      have hall := hx.resolve_left hz
      rw [hall n (Nat.lt_succ_self n), he.mpr
        (Or.inr fun i hi => hall i (Nat.lt_succ_of_lt hi))]

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Exactness of the product bound for two given trajectories on a finite horizon.
At every stage with a nonzero total product, a common output event must separate
all surplus and deficit rows for the current input laws. -/
theorem schedule_contraction_eq_iff (P : ℕ → S → FinDist S) (μ ν : ℕ → FinDist S)
    (n : ℕ) (hμ : ∀ i < n, μ (i + 1) = finMixture (μ i) (P i))
    (hν : ∀ i < n, ν (i + 1) = finMixture (ν i) (P i)) :
    (∑ s, |(μ n).pmf s - (ν n).pmf s|) =
        (∏ i ∈ Finset.range n, dobrushin (P i)) * ∑ s, |(μ 0).pmf s - (ν 0).pmf s| ↔
      (∏ i ∈ Finset.range n, dobrushin (P i)) = 0 ∨
      ∀ i < n, ∃ A : Finset S, ∀ a b,
        (ν i).pmf a < (μ i).pmf a → (μ i).pmf b < (ν i).pmf b →
        (∑ s ∈ A, (P i a).pmf s) - (∑ s ∈ A, (P i b).pmf s) = dobrushin (P i) := by
  let d := fun i => ∑ s, |(μ i).pmf s - (ν i).pmf s|
  let q := fun i => dobrushin (P i)
  have hn (i) : 0 ≤ d i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc (i) := (isLeast_finMixture_lipschitz_rowDiameter (P i)).1
  have hstep (i) (hi : i < n) : d (i + 1) ≤ q i * d i := by
    unfold d
    rw [hμ i hi, hν i hi]
    exact (hc i).2 _ _
  refine (sharp_product d q n hn (fun i => (hc i).1) hstep).2.trans ?_
  apply or_congr Iff.rfl
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  unfold d q
  rw [hμ i hi, hν i hi]
  exact sum_abs_finMixture_sub_eq_iff _ _ _

end MathEconLib.Probability.FinDist
