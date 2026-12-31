/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TransportRepair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A sharp two-row, two-column boundary for transport repair -/

@[expose] public noncomputable section

namespace MathEconLibTest.TransportRepair

open MathEconLib.Probability MathEconLib.Probability.FinDist
open MathEconLib.Probability.FinDist.TransportRepair

/-- The uniform diagonal plan. -/
def diagonal : FinDist (Fin 2 × Fin 2) :=
  ⟨fun z => if z.1 = z.2 then 1 / 2 else 0,
    by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num,
    by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

/-- The uniform shifted plan. -/
def shifted : FinDist (Fin 2 × Fin 2) :=
  ⟨fun z => if z.1 = z.2 then 0 else 1 / 2,
    by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num,
    by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

/-- The upper-triangular tight cells; only the wrap cell is forbidden. -/
def allowed : Set (Fin 2 × Fin 2) := {z | z.1 ≤ z.2}

private theorem diagonal_apply (z : Fin 2 × Fin 2) :
    diagonal z = if z.1 = z.2 then 1 / 2 else 0 := rfl

private theorem shifted_apply (z : Fin 2 × Fin 2) :
    shifted z = if z.1 = z.2 then 0 else 1 / 2 := rfl

theorem diagonal_supported : SupportedOn allowed diagonal := by
  rintro ⟨i, j⟩ hz
  fin_cases i <;> fin_cases j <;> norm_num [allowed, diagonal_apply] at hz ⊢

theorem matching_marginals : SameMarginals diagonal shifted := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [Fin.sum_univ_two, diagonal_apply, shifted_apply]

/-- An actual conformal four-edge cycle, with two units of absolute
discrepancy in each direction. -/
def squareDirection : Direction allowed diagonal shifted where
  weight z := if z.1 = z.2 then -1 else 1
  signed := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num
  positive := by
    rintro ⟨i, j⟩ h
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, shifted_apply] at h ⊢
  negative := by
    rintro ⟨i, j⟩ h
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, shifted_apply] at h ⊢
  row_balance := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  col_balance := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  hits_bad := ⟨(1, 0), by norm_num [allowed], by norm_num⟩
  length_bound := by
    norm_num [tariff, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem shifted_badMass : badMass allowed shifted = 1 / 2 := by
  classical
  unfold badMass FinDist.probEvent
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, allowed, shifted_apply]

theorem shifted_tv : shifted.tv diagonal = 1 := by
  unfold FinDist.tv
  simp only [FinDist.pmf_eq_coe, shifted_apply, diagonal_apply, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]

/-- The equal-marginal, upper-triangular reference coupling is unique. -/
theorem supported_unique (r : FinDist (Fin 2 × Fin 2))
    (hm : SameMarginals diagonal r) (hs : SupportedOn allowed r) : r = diagonal := by
  have hz : r (1, 0) = 0 := hs (1, 0) (by norm_num [allowed])
  have h00 := hm.2 0
  have h01 := hm.1 0
  have h11 := hm.1 1
  norm_num [Fin.sum_univ_two, diagonal_apply, hz] at h00 h01 h11
  have ha : r (0, 0) = 1 / 2 := by linarith
  have hb : r (0, 1) = 0 := by linarith
  have hc : r (1, 1) = 1 / 2 := by linarith
  apply FinDist.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [FinDist.pmf_eq_coe, diagonal_apply, ha, hb, hc, hz]

/-- The factor two is necessary already in the smallest nontrivial square. -/
theorem sharp_square (r : FinDist (Fin 2 × Fin 2))
    (hm : SameMarginals diagonal r) (hs : SupportedOn allowed r) :
    shifted.tv r = tariff (Fin 2) (Fin 2) * badMass allowed shifted := by
  rw [supported_unique r hm hs, shifted_tv, shifted_badMass]
  norm_num [tariff]

/-- The unconditional repair endpoint attains the sharp two-by-two example. -/
theorem unconditional_square :
    ∃ r : FinDist (Fin 2 × Fin 2), SameMarginals shifted r ∧
      SupportedOn allowed r ∧ shifted.tv r = 1 ∧ r = diagonal := by
  obtain ⟨r, hqr, hr, _⟩ :=
    exists_supported_repair allowed diagonal shifted diagonal_supported matching_marginals
  have hdiag : SameMarginals diagonal r :=
    ⟨fun i => (matching_marginals.1 i).trans (hqr.1 i),
      fun j => (matching_marginals.2 j).trans (hqr.2 j)⟩
  have heq := supported_unique r hdiag hr
  exact ⟨r, hqr, hr, by rw [heq, shifted_tv], heq⟩

end MathEconLibTest.TransportRepair
