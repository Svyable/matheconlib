/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting prices for efficient linear activities

For feasible nonnegative activity levels subject to finitely many linear
resource constraints, weak output efficiency is equivalent to supporting
nonnegative, nonzero output weights. Strong output efficiency is equivalent
to strictly positive supporting output weights.

The forward implications use the native finite LP price theorem on two
auxiliary feasible problems whose objectives are bounded by the incumbent
itself. No global boundedness of the activity set is needed. Strictly
positive support uses the polyhedral structure, not mere convexity.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.ActivityEfficiency

open Matrix Finset MathEconLib.Optimization.FiniteLP

variable {R I J : Type*} [Fintype R] [Fintype I] [Fintype J]

private def aux (A : Matrix R I ℝ) (B : Matrix J I ℝ) :
    Matrix (R ⊕ J) (I ⊕ Unit) ℝ :=
  fun r i => match r, i with
    | .inl r, .inl i => A r i
    | .inl _, .inr _ => 0
    | .inr j, .inl i => -B j i
    | .inr _, .inr _ => 1

private def bound (b : R → ℝ) (B : Matrix J I ℝ) (x : I → ℝ) : R ⊕ J → ℝ :=
  Sum.elim b fun j => -(B *ᵥ x) j

private def extend (x : I → ℝ) (t : ℝ) : I ⊕ Unit → ℝ :=
  Sum.elim x fun _ => t

private def old (z : I ⊕ Unit → ℝ) : I → ℝ := fun i => z (.inl i)

private def slack (z : I ⊕ Unit → ℝ) : ℝ := z (.inr ())

omit [Fintype I] in
private theorem old_extend (y : I → ℝ) (t : ℝ) : old (extend y t) = y := rfl

omit [Fintype I] in
private theorem slack_extend (y : I → ℝ) (t : ℝ) : slack (extend y t) = t := rfl

omit [Fintype R] [Fintype J] in
private theorem aux_left (A : Matrix R I ℝ) (B : Matrix J I ℝ)
    (z : I ⊕ Unit → ℝ) (r : R) : (aux A B *ᵥ z) (.inl r) = (A *ᵥ old z) r := by
  simp [aux, old, mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype R] [Fintype J] in
private theorem aux_right (A : Matrix R I ℝ) (B : Matrix J I ℝ)
    (z : I ⊕ Unit → ℝ) (j : J) :
    (aux A B *ᵥ z) (.inr j) = slack z - (B *ᵥ old z) j := by
  simp [aux, old, slack, mulVec, dotProduct, Fintype.sum_sum_type,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

omit [Fintype R] [Fintype J] in
private theorem incumbent (A : Matrix R I ℝ) (b : R → ℝ) (B : Matrix J I ℝ)
    {x : I → ℝ} (hx : Feasible A b x) :
    Feasible (aux A B) (bound b B x) (extend x 0) := by
  constructor
  · intro i
    cases i with
    | inl i => exact hx.1 i
    | inr i => exact le_rfl
  · intro r
    cases r with
    | inl r =>
      change (aux A B *ᵥ extend x 0) (.inl r) ≤ b r
      rw [aux_left, old_extend]
      exact hx.2 r
    | inr j =>
      change (aux A B *ᵥ extend x 0) (.inr j) ≤ -(B *ᵥ x) j
      rw [aux_right, old_extend, slack_extend, zero_sub]

omit [Fintype R] [Fintype J] in
private theorem feasible_old {A : Matrix R I ℝ} {b : R → ℝ} {B : Matrix J I ℝ}
    {x : I → ℝ} {z : I ⊕ Unit → ℝ}
    (hz : Feasible (aux A B) (bound b B x) z) : Feasible A b (old z) := by
  refine ⟨fun i => hz.1 (.inl i), fun r => ?_⟩
  simpa [aux_left, bound] using hz.2 (.inl r)

omit [Fintype R] [Fintype J] in
private theorem output_dominates {A : Matrix R I ℝ} {b : R → ℝ} {B : Matrix J I ℝ}
    {x : I → ℝ} {z : I ⊕ Unit → ℝ}
    (hz : Feasible (aux A B) (bound b B x) z) (j : J) :
    slack z + (B *ᵥ x) j ≤ (B *ᵥ old z) j := by
  have h := hz.2 (Sum.inr j)
  rw [aux_right] at h
  change slack z - (B *ᵥ old z) j ≤ -(B *ᵥ x) j at h
  linarith

private theorem cover_le {M : Matrix R I ℝ} {c : I → ℝ} {p : R → ℝ}
    (hp : Covers M c p) {y : I → ℝ} (hy : ∀ i, 0 ≤ y i) :
    dotProduct c y ≤ dotProduct (M *ᵥ y) p := by
  rw [← accounting M p y]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp.2 i) (hy i)

private theorem row_bill (A : Matrix R I ℝ) (B : Matrix J I ℝ)
    (p : R ⊕ J → ℝ) (y : I → ℝ) :
    dotProduct (aux A B *ᵥ extend y 0) p =
      dotProduct (A *ᵥ y) (fun r => p (.inl r)) -
        dotProduct (B *ᵥ y) (fun j => p (.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type, aux_left, aux_right, old_extend, slack_extend,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem cap_bill (b : R → ℝ) (B : Matrix J I ℝ)
    (p : R ⊕ J → ℝ) (x : I → ℝ) :
    dotProduct (bound b B x) p = dotProduct b (fun r => p (.inl r)) -
        dotProduct (B *ᵥ x) (fun j => p (.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type, bound, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

omit [Fintype J] in
private theorem capacity_le {A : Matrix R I ℝ} {b : R → ℝ} {y : I → ℝ}
    (hy : Feasible A b y) (p : R ⊕ J → ℝ) (hp : ∀ r, 0 ≤ p r) :
    dotProduct (A *ᵥ y) (fun r => p (.inl r)) ≤ dotProduct b (fun r => p (.inl r)) :=
  Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hy.2 r) (hp (.inl r))

private theorem slack_objective (z : I ⊕ Unit → ℝ) :
    dotProduct (extend (fun _ : I => 0) 1) z = slack z := by
  simp [dotProduct, Fintype.sum_sum_type, extend, slack]

private theorem sum_objective (B : Matrix J I ℝ) (z : I ⊕ Unit → ℝ) :
    dotProduct (extend (B.transpose *ᵥ (fun _ => 1)) 0) z =
      ∑ j, (B *ᵥ old z) j := by
  calc
    _ = dotProduct (B.transpose *ᵥ (fun _ => 1)) (old z) := by
      simp [dotProduct, Fintype.sum_sum_type, extend, old]
    _ = dotProduct (B *ᵥ old z) (fun _ => 1) := accounting B _ _
    _ = _ := by simp [dotProduct]

omit [Fintype R] in
/-- An attained feasible incumbent is weakly output efficient iff a
nonnegative output-price vector with a positive coordinate supports it.
No boundedness assumption on the original feasible region is imposed. -/
theorem weak_efficient_iff [Finite R] (A : Matrix R I ℝ) (b : R → ℝ) (B : Matrix J I ℝ)
    [Nonempty J] {x : I → ℝ} (hx : Feasible A b x) :
    (∀ y, Feasible A b y → ¬ ∀ j, (B *ᵥ x) j < (B *ᵥ y) j) ↔
      ∃ q : J → ℝ, (∀ j, 0 ≤ q j) ∧ (∃ j, 0 < q j) ∧
        ∀ y, Feasible A b y → dotProduct (B *ᵥ y) q ≤ dotProduct (B *ᵥ x) q := by
  classical
  let : Fintype R := Fintype.ofFinite R
  constructor
  · intro h
    have hb : ∀ z, Feasible (aux A B) (bound b B x) z →
        dotProduct (extend (fun _ : I => 0) 1) z ≤ 0 := by
      intro z hz
      rw [slack_objective]
      by_contra! ht
      exact h (old z) (feasible_old hz) fun j => by
        linarith [output_dominates hz j]
    obtain ⟨p, hp, hcap⟩ := prices (incumbent A b B hx) hb
    let q : J → ℝ := fun j => p (.inr j)
    have hmass : 1 ≤ ∑ j, q j := by
      have hc := hp.2 (Sum.inr ())
      simpa [aux, extend, q, transpose_apply, mulVec, dotProduct,
        Fintype.sum_sum_type] using hc
    have hpos : ∃ j, 0 < q j := by
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
      refine ⟨j, ?_⟩
      by_contra! hn
      have hz : (∑ k, q k) ≤ 0 :=
        Finset.sum_nonpos fun k hk => (hj k hk).trans hn
      linarith
    refine ⟨q, fun j => hp.1 (.inr j), hpos, ?_⟩
    intro y hy
    have he := cover_le hp (y := extend y 0) (fun i => by
      cases i with
      | inl i => exact hy.1 i
      | inr i => exact le_rfl)
    rw [slack_objective, row_bill] at he
    rw [cap_bill] at hcap
    have hr := capacity_le hy p hp.1
    change 0 ≤ _ - dotProduct (B *ᵥ y) q at he
    change _ - dotProduct (B *ᵥ x) q ≤ 0 at hcap
    linarith
  · rintro ⟨q, hq, ⟨j, hj⟩, hs⟩ y hy hlt
    have hh : dotProduct (B *ᵥ x) q < dotProduct (B *ᵥ y) q :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hlt i).le (hq i))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (hlt j) hj⟩
    exact hh.not_ge (hs y hy)

omit [Fintype R] in
/-- Strong output efficiency in the finite linear technology is equivalent
to support by strictly positive output weights. In the forward direction the
dual output multipliers plus one yield the strictly positive price vector. -/
theorem strong_efficient_iff [Finite R] (A : Matrix R I ℝ) (b : R → ℝ) (B : Matrix J I ℝ)
    {x : I → ℝ} (hx : Feasible A b x) :
    (∀ y, Feasible A b y → (∀ j, (B *ᵥ x) j ≤ (B *ᵥ y) j) →
      ¬ ∃ j, (B *ᵥ x) j < (B *ᵥ y) j) ↔
      ∃ q : J → ℝ, (∀ j, 0 < q j) ∧
        ∀ y, Feasible A b y → dotProduct (B *ᵥ y) q ≤ dotProduct (B *ᵥ x) q := by
  classical
  let : Fintype R := Fintype.ofFinite R
  constructor
  · intro h
    have hb : ∀ z, Feasible (aux A B) (bound b B x) z →
        dotProduct (extend (B.transpose *ᵥ (fun _ => 1)) 0) z ≤
          ∑ j, (B *ᵥ x) j := by
      intro z hz
      rw [sum_objective]
      have hle (j : J) : (B *ᵥ x) j ≤ (B *ᵥ old z) j := by
        have ht : 0 ≤ slack z := hz.1 (Sum.inr ())
        exact (le_add_of_nonneg_left ht).trans (output_dominates hz j)
      have he := h (old z) (feasible_old hz) hle
      exact Finset.sum_le_sum fun j _ => le_of_not_gt fun hj => he ⟨j, hj⟩
    obtain ⟨p, hp, hcap⟩ := prices (incumbent A b B hx) hb
    let q : J → ℝ := fun j => 1 + p (.inr j)
    refine ⟨q, fun j => by dsimp [q]; linarith [hp.1 (Sum.inr j)], ?_⟩
    intro y hy
    have he := cover_le hp (y := extend y 0) (fun i => by
      cases i with
      | inl i => exact hy.1 i
      | inr i => exact le_rfl)
    rw [sum_objective, row_bill] at he
    rw [cap_bill] at hcap
    have hr := capacity_le hy p hp.1
    change ∑ j, (B *ᵥ y) j ≤ _ at he
    change dotProduct (B *ᵥ y) q ≤ dotProduct (B *ᵥ x) q
    simp only [dotProduct, q, mul_add, mul_one, Finset.sum_add_distrib]
    have hyx : (∑ j, (B *ᵥ y) j) + dotProduct (B *ᵥ y) (fun j => p (.inr j)) ≤
        (∑ j, (B *ᵥ x) j) + dotProduct (B *ᵥ x) (fun j => p (.inr j)) := by
      linarith
    exact hyx
  · rintro ⟨q, hq, hs⟩ y hy hle ⟨j, hj⟩
    have hh : dotProduct (B *ᵥ x) q < dotProduct (B *ᵥ y) q :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (hq i).le)
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right hj (hq j)⟩
    exact hh.not_ge (hs y hy)

end MathEconLibExamples.ActivityEfficiency
