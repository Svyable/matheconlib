/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefIndependentRows
import Mathlib.Tactic

/-! Independent-row Leontief regression controls: a correlated productive
pair with no common surplus, and a non-box row-independent family. -/

@[expose] public noncomputable section
namespace MathEconLibTest.LeontiefIndependentRows

open Matrix MathEconLibExamples.Leontief

/-- A two-sector vector. -/
def vec (a b : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then a else b

/-- One directed intermediate input requirement, with no return edge. -/
def forward : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 1 then 2 else 0

/-- The opposite intermediate input requirement. -/
def backward : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 1 ∧ j = 0 then 2 else 0

/-- Each of the two correlated technologies is individually productive. -/
theorem both_productive : Productive forward ∧ Productive backward := by
  constructor
  · refine ⟨vec 3 1, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [vec]
    · intro i
      fin_cases i <;> norm_num [forward, vec, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨vec 1 3, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [vec]
    · intro i
      fin_cases i <;> norm_num [backward, vec, mulVec, dotProduct, Fin.sum_univ_two]

/-- Nevertheless no common positive surplus exists: the two inequalities
would require both coordinates to exceed twice the other coordinate. -/
theorem no_common_surplus :
    ¬∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, (forward *ᵥ w) i < w i) ∧ (∀ i, (backward *ᵥ w) i < w i) := by
  rintro ⟨w, hw, hf, hb⟩
  have h0 := hf 0
  have h1 := hb 1
  norm_num [forward, backward, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith [hw 0, hw 1]

/-- Splicing the two directed requirements creates a nonproductive cycle. -/
theorem spliced_nonproductive : ¬ Productive (rowSplice forward backward 1) := by
  rintro ⟨w, hw, hs⟩
  apply no_common_surplus
  refine ⟨w, hw, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [rowSplice_mulVec] using hs 0
    · norm_num [forward, mulVec, dotProduct, Fin.sum_univ_two]
      exact hw 1
  · intro i
    fin_cases i
    · norm_num [backward, mulVec, dotProduct, Fin.sum_univ_two]
      exact hw 0
    · simpa [rowSplice_mulVec] using hs 1

/-- Two incomparable row-0 choices, both with identical zero row 1. -/
def diagonalHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 / 2 else 0

/-- The other row-0 choice uses the second sector instead of itself. -/
def crossHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 1 then 1 / 2 else 0

/-- Neither technology dominates the other entrywise. -/
theorem incomparable :
    ¬(∀ i j, diagonalHalf i j ≤ crossHalf i j) ∧
    ¬(∀ i j, crossHalf i j ≤ diagonalHalf i j) := by
  constructor
  · intro h
    have h0 := h 0 0
    norm_num [diagonalHalf, crossHalf] at h0
  · intro h
    have h1 := h 0 1
    norm_num [diagonalHalf, crossHalf] at h1

/-- The actual finite admitted family, with no entrywise largest member. -/
def family : Finset (Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  exact {diagonalHalf, crossHalf}

/-- Row splicing is allowed because only one row varies. -/
theorem family_closed :
    ∀ A ∈ family, ∀ B ∈ family, ∀ i, rowSplice A B i ∈ family := by
  classical
  intro A hA B hB i
  have hz (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : T ∈ family) (j : Fin 2) :
      T 1 j = 0 := by
    simp only [family, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> norm_num [diagonalHalf, crossHalf]
  have he : rowSplice A B i = if i = 0 then B else A := by
    ext j k
    fin_cases i <;> fin_cases j <;> simp [rowSplice, hz A hA, hz B hB]
  rw [he]
  split
  · exact hB
  · exact hA

/-- Both diagonal and cross-row technologies admit a common positive
surplus; the family is nonnegative and productive. -/
theorem family_productive :
    ∀ A ∈ family, Productive A := by
  classical
  intro A hA
  have h : A = diagonalHalf ∨ A = crossHalf := by
    simpa [family] using hA
  rcases h with rfl | rfl
  · refine ⟨vec 2 1, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [vec]
    · intro i
      fin_cases i <;> norm_num [diagonalHalf, vec, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨vec 2 1, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [vec]
    · intro i
      fin_cases i <;> norm_num [crossHalf, vec, mulVec, dotProduct, Fin.sum_univ_two]

end MathEconLibTest.LeontiefIndependentRows
