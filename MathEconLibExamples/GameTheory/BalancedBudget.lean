/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.LinearAlgebra.Farkas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Balanced coalitions and the cost of retaining members

A coalition can redistribute its outside earnings among its members. A budget covers
all such threats if it can be divided into signed payments meeting every coalition's
claim. A grant available only for full membership increases the budget without changing
the outside claims. At the original grand-coalition value the criterion is the finite
Bondareva–Shapley theorem.

The proof applies Alexis Akira Toda's mixed algebraic Farkas lemma to weights on
coalitions. The unrestricted equality multipliers are the payments.

## References

* O. N. Bondareva (1963), Some applications of linear programming methods to the theory
  of cooperative games, Problemy Kibernetiki 10, 119–139.
* L. S. Shapley (1967), On balanced sets and cores, Naval Research Logistics Quarterly
  14, 453–460. https://doi.org/10.1002/nav.3800140404
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.BalancedBudget

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Each member receives total weight one across the coalitions containing them. -/
def Balanced (w : Finset I → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ ∀ i : I, ∑ S : Finset I, (if i ∈ S then w S else 0) = 1

/-- A weighted collection of threats gives a lower bound on every feasible budget. -/
theorem lower_bound {v w : Finset I → ℝ} {x : I → ℝ}
    (hw : Balanced w) (hx : ∀ S, v S ≤ ∑ i ∈ S, x i) :
    ∑ S, w S * v S ≤ ∑ i, x i := by
  calc
    _ ≤ ∑ S, w S * ∑ i ∈ S, x i :=
      sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx S) (hw.1 S)
    _ = ∑ S : Finset I, ∑ i : I, (if i ∈ S then w S else 0) * x i := by
      refine sum_congr rfl fun S _ => ?_
      simp [mul_sum, ite_mul, ← sum_filter]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, hw.2, one_mul]

private abbrev Space (I : Type*) := ℝ × (Finset I → ℝ)

private def coord (S : Finset I) : Module.Dual ℝ (Space I) where
  toFun z := z.2 S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def gap (v : Finset I → ℝ) (B : ℝ) : Module.Dual ℝ (Space I) where
  toFun z := z.1 * B - ∑ S, z.2 S * v S
  map_add' x y := by
    change (x.1 + y.1) * B - (∑ S, (x.2 S + y.2 S) * v S) = _
    simp only [add_mul, sum_add_distrib]
    ring
  map_smul' c x := by
    change c * x.1 * B - (∑ S, c * x.2 S * v S) =
      c * (x.1 * B - ∑ S, x.2 S * v S)
    simp only [mul_sub, mul_sum, mul_assoc]

private def member (i : I) (S : Finset I) : ℝ := if i ∈ S then 1 else 0

private theorem gap_apply (v : Finset I → ℝ) (B : ℝ) (z : Space I) :
    gap v B z = z.1 * B - ∑ S, z.2 S * v S := rfl

private theorem coord_apply (S : Finset I) (z : Space I) : coord S z = z.2 S := rfl

/-- At zero common coverage only the empty coalition can have positive weight. -/
private theorem scale_bound [Nonempty I] {v : Finset I → ℝ} {B : ℝ} (hv : v ∅ = 0)
    (test : ∀ w, Balanced w → ∑ S, w S * v S ≤ B)
    (w : Finset I → ℝ) (t : ℝ) (hw : ∀ S, 0 ≤ w S)
    (ht : ∀ i : I, ∑ S : Finset I, (if i ∈ S then w S else 0) = t) :
    ∑ S, w S * v S ≤ t * B := by
  have hn (i : I) (S : Finset I) : 0 ≤ (if i ∈ S then w S else 0) := by
    split
    · exact hw S
    · exact le_rfl
  have hzero : 0 ≤ t := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← ht i]
    exact sum_nonneg fun S _ => hn i S
  rcases hzero.eq_or_lt with he | hp
  · have hz (S : Finset I) : w S * v S = 0 := by
      rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · rw [h, hv, mul_zero]
      have hle := single_le_sum (f := fun T : Finset I => if i ∈ T then w T else 0)
        (fun T _ => hn i T) (mem_univ S)
      rw [ht i, ite_eq_left hi, ← he] at hle
      rw [le_antisymm hle (hw S), zero_mul]
    simp [hz, ← he]
  · have hb : Balanced (fun S => w S / t) := by
      refine ⟨fun S => div_nonneg (hw S) hp.le, fun i => ?_⟩
      calc
        _ = (∑ S : Finset I, (if i ∈ S then w S else 0)) / t := by
          rw [sum_div]
          refine sum_congr rfl fun S _ => ?_
          split <;> simp
        _ = 1 := by rw [ht i, div_self hp.ne']
    have h := test _ hb
    simp only [div_mul_eq_mul_div, ← sum_div] at h
    rw [div_le_iff₀ hp, mul_comm B] at h
    exact h

/-- Every balanced lower bound holds iff the given budget can pay all claims.
Taking B equal to the grand coalition's worth gives the classical core criterion. -/
theorem budget_iff [Nonempty I] (v : Finset I → ℝ) (hv : v ∅ = 0) (B : ℝ) :
    (∃ x : I → ℝ, (∑ i, x i) = B ∧ ∀ S, v S ≤ ∑ i ∈ S, x i) ↔
      ∀ w, Balanced w → ∑ S, w S * v S ≤ B := by
  constructor
  · rintro ⟨x, he, hx⟩ w hw
    exact (lower_bound hw hx).trans he.le
  · intro test
    obtain ⟨c, x, hc, hf⟩ :=
      Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg
        univ coord (fun i : I => gap (member i) 1) (gap v B) (by
          intro z hz he
          rw [gap_apply]
          apply sub_nonneg.mpr
          refine scale_bound hv test z.2 z.1 (fun S => hz S (mem_univ S)) ?_
          intro i
          have h := he i
          simp [gap_apply, member, mul_ite] at h
          exact (sub_eq_zero.mp h).symm)
    have eval (z : Space I) := congrArg (fun f : Module.Dual ℝ (Space I) => f z) hf
    refine ⟨x, ?_, fun S => ?_⟩
    · have h := eval (1, fun _ => 0)
      simp [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        coord_apply, gap_apply] at h
      exact h.symm
    · have h := eval (0, fun T => if T = S then 1 else 0)
      simp [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        coord_apply, gap_apply, ite_mul, mul_ite] at h
      simp [member, mul_ite, ← sum_filter] at h
      linarith only [h, hc S]

end MathEconLib.Examples.BalancedBudget
