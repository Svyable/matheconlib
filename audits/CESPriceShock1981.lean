/-
Independent review client for Feng Lin's CES development.
Source under review: flin2/matheconlib@80a49beb6c3ece13919eefb9a03ee99e6145835f
-/
module

import MathEconLib.Demand.CES
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent CES finite price-shock review

Exact review client for the pinned upstream CES API.
-/

set_option linter.privateModule false

open MeasureTheory MathEconLib.Demand
open scoped BigOperators

namespace IndependentCESReview

noncomputable section

private theorem unit_spending_share {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {σ : ℝ} (hσ : σ ≠ 1) {b p : I → ℝ}
    (hp : ∀ i, 0 < p i) (hA : 0 < ∑ i, b i * p i ^ (1 - σ)) (j : I) :
    p j * cesDemand (Measure.count : Measure I) σ b p 1 j =
      (b j * p j ^ (1 - σ)) / ∑ i, b i * p i ^ (1 - σ) := by
  rw [cesDemand_eq hσ hp (by simpa only [integral_count] using hA), integral_count,
    sub_eq_add_neg 1 σ, Real.rpow_add (hp j), Real.rpow_one]
  ring

/-- Exact finite one-good proportional price shock. At positive budgets the two
    unit-spending terms are the observed baseline and new expenditure shares. -/
theorem single_price_shock {I : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {σ shock : ℝ}
    (hσ : σ ≠ 1) (hshock : 0 < shock) {b p : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hb_pos : ∃ i, 0 < b i) (hp : ∀ i, 0 < p i) (j : I) :
    let p' : I → ℝ := fun i => if i = j then shock * p i else p i
    let A : ℝ := ∑ i, b i * p i ^ (1 - σ)
    let s : ℝ := b j * p j ^ (1 - σ) / A
    let f : ℝ := 1 - s + s * shock ^ (1 - σ)
    cesPriceIndex (Measure.count : Measure I) σ b p' /
      cesPriceIndex (Measure.count : Measure I) σ b p = f ^ (1 / (1 - σ)) ∧
    p j * cesDemand (Measure.count : Measure I) σ b p 1 j = s ∧
    p' j * cesDemand (Measure.count : Measure I) σ b p' 1 j =
      s * shock ^ (1 - σ) / f := by
  let p' : I → ℝ := fun i => if i = j then shock * p i else p i
  let W : I → ℝ := fun i => b i * p i ^ (1 - σ)
  let A : ℝ := ∑ i, W i
  let A' : ℝ := ∑ i, b i * p' i ^ (1 - σ)
  let s : ℝ := W j / A
  let f : ℝ := 1 - s + s * shock ^ (1 - σ)
  change cesPriceIndex Measure.count σ b p' / cesPriceIndex Measure.count σ b p =
    f ^ (1 / (1 - σ)) ∧ p j * cesDemand Measure.count σ b p 1 j = s ∧
    p' j * cesDemand Measure.count σ b p' 1 j = s * shock ^ (1 - σ) / f
  have hp' (i : I) : 0 < p' i := by
    by_cases hi : i = j
    · simp only [p', ite_eq_left hi]; exact mul_pos hshock (hp i)
    · simp only [p', ite_eq_right hi]; exact hp i
  obtain ⟨k, hk⟩ := hb_pos
  have hA : 0 < A :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hb i) (Real.rpow_pos_of_pos (hp i) _).le)
      ⟨k, Finset.mem_univ k, mul_pos hk (Real.rpow_pos_of_pos (hp k) _)⟩
  have hA' : 0 < A' :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hb i) (Real.rpow_pos_of_pos (hp' i) _).le)
      ⟨k, Finset.mem_univ k, mul_pos hk (Real.rpow_pos_of_pos (hp' k) _)⟩
  have hterm (i : I) : b i * p' i ^ (1 - σ) =
      W i + (if i = j then (shock ^ (1 - σ) - 1) * W j else 0) := by
    by_cases hi : i = j
    · subst i
      simp only [p', ite_eq_left rfl, ite_true, Real.mul_rpow hshock.le (hp j).le, W]
      ring
    · simp [p', hi, W]
  have hAeq : A' = A + (shock ^ (1 - σ) - 1) * W j := by
    change (∑ i, b i * p' i ^ (1 - σ)) = (∑ i, W i) + (shock ^ (1 - σ) - 1) * W j
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hratio : A' / A = f := by
    dsimp only [f, s]
    rw [hAeq]
    field_simp [hA.ne'] <;> ring
  refine ⟨?_, unit_spending_share hσ hp hA j, ?_⟩
  · rw [cesPriceIndex, cesPriceIndex, integral_count, integral_count]
    change A' ^ (1 / (1 - σ)) / A ^ (1 / (1 - σ)) = _
    rw [← Real.div_rpow hA'.le hA.le, hratio]
  · rw [unit_spending_share hσ hp' hA' j]
    change b j * p' j ^ (1 - σ) / A' = s * shock ^ (1 - σ) / f
    rw [← hratio]
    simp only [p', ite_eq_left rfl, ite_true, Real.mul_rpow hshock.le (hp j).le, s, W]
    field_simp [hA.ne', hA'.ne'] <;> ring

#print axioms single_price_shock

end

end IndependentCESReview
