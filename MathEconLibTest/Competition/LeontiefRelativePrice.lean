/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefRelativePrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Positive inverse and charge-residual controls -/

@[expose] public noncomputable section

open Matrix MathEconLib.BirkhoffHopf MathEconLibExamples.Leontief.RelativePrice

namespace MathEconLibTest.LeontiefRelativePrice

/-- Every sector uses a quarter unit of each intermediate input. -/
def mixingA : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 4

/-- The exact two-sector Leontief inverse. -/
def mixingL : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = j then 3 / 2 else 1 / 2

theorem mixing_right_inv : (1 - mixingA) * mixingL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mixingA, mixingL]

theorem mixing_left_inv : mixingL * (1 - mixingA) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mixingA, mixingL]

theorem mixing_isUnit : IsUnit (1 - mixingA) :=
  ⟨⟨1 - mixingA, mixingL, mixing_right_inv, mixing_left_inv⟩, rfl⟩

theorem mixing_inverse : (1 - mixingA)⁻¹ = mixingL :=
  Matrix.inv_eq_right_inv mixing_right_inv

theorem mixing_inverse_pos (i j : Fin 2) : 0 < ((1 - mixingA)⁻¹) i j := by
  rw [mixing_inverse, mixingL]
  split <;> norm_num

theorem mixing_cross_ratio : CrossRatioBound ((1 - mixingA)⁻¹)ᵀ 3 := by
  rw [mixing_inverse]
  intro j l i k
  fin_cases j <;> fin_cases l <;> fin_cases i <;> fin_cases k <;>
    norm_num [mixingL, Matrix.transpose_apply]

/-- Candidate prices (13/2, 7/2). -/
def candidate : Fin 2 → ℝ := fun i ↦ if i = 0 then 13 / 2 else 7 / 2

/-- Candidate primary charges (4,1). -/
def observedCharge : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1

theorem candidate_charge : impliedCharge mixingA candidate = observedCharge := by
  funext i
  fin_cases i <;> norm_num [impliedCharge, candidate, observedCharge, mixingA,
    Pi.sub_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

theorem candidate_charge_pos (i : Fin 2) : 0 < impliedCharge mixingA candidate i := by
  rw [candidate_charge]
  fin_cases i <;> norm_num [observedCharge]

theorem target_price : priceUpdate mixingA (fun _ ↦ 1) = fun _ ↦ 2 := by
  funext i
  rw [priceUpdate, mixing_inverse]
  fin_cases i <;> norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, mixingL]

/-- Real positive-charge certificate with the inverse-derived coefficient 1/2. -/
theorem example_relative_error :
    logPriceGap candidate (fun _ ↦ 2) ≤ (1 / 2 : ℝ) * logPriceGap observedCharge (fun _ ↦ 1) := by
  have h := logPriceGap_le_chargeResidual mixingA mixing_isUnit mixing_inverse_pos
    (q := 3) (by norm_num) mixing_cross_ratio candidate (fun _ ↦ 1)
    candidate_charge_pos (fun _ ↦ zero_lt_one)
  rw [target_price, candidate_charge] at h
  norm_num at h
  exact h

/-- A concrete normalized-coordinate certificate, with sector 1 as numeraire. -/
theorem example_numeraire_error :
    |Real.log (13 / 7 : ℝ)| ≤ (1 / 2 : ℝ) * logPriceGap observedCharge (fun _ ↦ 1) := by
  have h := normalized_logError_le_chargeResidual mixingA mixing_isUnit mixing_inverse_pos
    (q := 3) (by norm_num) mixing_cross_ratio candidate (fun _ ↦ 1)
    candidate_charge_pos (fun _ ↦ zero_lt_one) 1 0
  rw [target_price, candidate_charge] at h
  norm_num [normalizePrice, candidate] at h
  convert h using 1 <;> norm_num

/-- Positive candidate prices need not imply positive primary charges. -/
theorem negative_implied_charge :
    impliedCharge mixingA (fun i ↦ if i = 0 then 1 else 4) 0 = -1 / 4 := by
  norm_num [impliedCharge, mixingA, Pi.sub_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- No intermediate mixing leaves all relative prices unchanged. -/
theorem identity_update (c : Fin 2 → ℝ) : priceUpdate 0 c = c := by
  simp [priceUpdate]

theorem identity_no_cross_ratio (q : ℝ) :
    ¬ CrossRatioBound (1 : Matrix (Fin 2) (Fin 2) ℝ) q := by
  intro h
  have hh := h 0 1 0 1
  norm_num [Matrix.one_apply] at hh

end MathEconLibTest.LeontiefRelativePrice

end
