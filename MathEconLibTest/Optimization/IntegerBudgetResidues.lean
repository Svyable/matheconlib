/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Optimization.IntegerBudgetResidues
import Mathlib.Tactic

/-! Regression checks for integer procurement menu decomposition and optimality. -/

@[expose] public noncomputable section
namespace MathEconLibTest.IntegerBudgetResidues

open MathEconLib.Examples.Optimization.IntegerBudgetResidues
open MathEconLib.Optimization
open scoped BigOperators

/-- Two goods with prices two and three. -/
def prices : Fin 2 → ℕ := fun i => if i = 0 then 2 else 3

/-- A native bundle with the two given amounts. -/
def pairBundle (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then a else b)

@[simp] theorem pairBundle_zero (a b : ℕ) : pairBundle a b 0 = a := by
  simp [pairBundle]

@[simp] theorem pairBundle_one (a b : ℕ) : pairBundle a b 1 = b := by
  simp [pairBundle]

/-- The price of a two-good bundle. -/
theorem weight_pair (q : Fin 2 →₀ ℕ) :
    Finsupp.weight prices q = 2 * q 0 + 3 * q 1 := by
  simp only [Finsupp.weight_eq_sum, Fin.sum_univ_two, prices, smul_eq_mul]
  norm_num; ring

/-- Every feasible plan at budget at most six is represented in a four-by-four
box; the box retains precisely the budget inequality, not all box entries. -/
def boxEquiv (B : ℕ) (hB : B ≤ 6) :
    BudgetBundle prices B ≃
      {p : Fin 4 × Fin 4 // 2 * p.1.val + 3 * p.2.val ≤ B} where
  toFun q := by
    have hq := q.property
    rw [weight_pair] at hq
    exact ⟨(⟨q.val 0, by omega⟩, ⟨q.val 1, by omega⟩), hq⟩
  invFun p :=
    ⟨pairBundle p.val.1.val p.val.2.val, by
      rw [weight_pair, pairBundle_zero, pairBundle_one]
      exact p.property⟩
  left_inv q := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp

/-- Exact plan counts at the four relevant small budgets, using a kernel
decidable finite box, with no numerical approximation. -/
theorem small_budget_counts :
    Nat.card (BudgetBundle prices 0) = 1 ∧
    Nat.card (BudgetBundle prices 1) = 1 ∧
    Nat.card (BudgetBundle prices 2) = 2 ∧
    Nat.card (BudgetBundle prices 3) = 3 ∧
    Nat.card (BudgetBundle prices 6) = 7 := by
  rw [Nat.card_congr (boxEquiv 0 (by decide)),
    Nat.card_congr (boxEquiv 1 (by decide)), Nat.card_congr (boxEquiv 2 (by decide)),
    Nat.card_congr (boxEquiv 3 (by decide)), Nat.card_congr (boxEquiv 6 (by decide))]
  simp only [Nat.card_eq_fintype_card]
  decide

/-- Residue labels (a,b) in the radix-two decomposition. -/
def bits (a b : Fin 2) : Fin 2 → Fin 2 := fun i => if i = 0 then a else b

/-- The four disjoint slices contain 3,1,2,1 plans, in lexicographic
order (00,01,10,11); the coarse donor upper bound is twelve. -/
theorem four_slice_counts :
    Nat.card (Slice prices 6 2 (bits 0 0)) = 3 ∧
    Nat.card (Slice prices 6 2 (bits 0 1)) = 1 ∧
    Nat.card (Slice prices 6 2 (bits 1 0)) = 2 ∧
    Nat.card (Slice prices 6 2 (bits 1 1)) = 1 := by
  have h := small_budget_counts
  simp only [slice_card, residueCost, Fin.sum_univ_two, bits, prices]
  norm_num
  exact ⟨h.2.2.2.1, h.2.1, h.2.2.1, h.1⟩

/-- With no cash, the expensive residue is empty, not a zero-quotient plan. -/
theorem unaffordable_residue_empty :
    Nat.card (Slice prices 0 2 (bits 1 1)) = 0 := by
  norm_num [slice_card, residueCost, Fin.sum_univ_two, bits, prices]

/-- A procurement objective rewarding exactly one unit of each good. -/
def targetUtility (q : Fin 2 →₀ ℕ) : ℝ :=
  if q 0 = 1 ∧ q 1 = 1 then 1 else 0

/-- The target bundle is an actual native global optimum, and all optima
have that same bundle. -/
theorem unique_target :
    pairBundle 1 1 ∈ (procurementProgram prices 6 targetUtility).solutions ∧
    ∀ q ∈ (procurementProgram prices 6 targetUtility).solutions, q = pairBundle 1 1 := by
  have hv : targetUtility (pairBundle 1 1) = 1 := by simp [targetUtility]
  have hb : pairBundle 1 1 ∈ (procurementProgram prices 6 targetUtility).feasible := by
    rw [mem_feasible_iff, weight_pair, pairBundle_zero, pairBundle_one]
    decide
  refine ⟨(ConstrainedProgram.mem_solutions_iff _).2 ⟨hb, ?_⟩, ?_⟩
  · intro q _
    change targetUtility q ≤ targetUtility (pairBundle 1 1)
    rw [hv]
    unfold targetUtility
    split <;> norm_num
  · intro q hq
    have hmax := ((ConstrainedProgram.mem_solutions_iff _).1 hq).2 hb
    change targetUtility (pairBundle 1 1) ≤ targetUtility q at hmax
    rw [hv] at hmax
    unfold targetUtility at hmax
    split at hmax
    · rename_i h
      ext i
      fin_cases i
      · simpa using h.1
      · simpa using h.2
    · norm_num at hmax

/-- Dropping all nonzero residues would destroy the unique target optimum. -/
theorem even_only_loses_optimum (q : Fin 2 →₀ ℕ) :
    targetUtility (rebuild 2 (bits 0 0) q) = 0 := by
  have h0 : rebuild 2 (bits 0 0) q 0 = q 0 * 2 := by
    simp [rebuild, bits, Nat.divModEquiv_symm_apply]
  have hne : rebuild 2 (bits 0 0) q 0 ≠ 1 := by omega
  simp [targetUtility, hne]

/-- Radix one cannot change any integer bundle. -/
theorem radix_one (q : Fin 2 →₀ ℕ) : rebuild 1 (fun _ => 0) q = q := by
  ext i
  simp [rebuild, Nat.divModEquiv_symm_apply]

/-- Zero unit cost is a genuine finiteness failure, even at budget zero. -/
theorem free_good_infinite :
    Infinite (BudgetBundle (fun _ : Fin 1 => 0) 0) := by
  let f (n : ℕ) : BudgetBundle (fun _ : Fin 1 => 0) 0 :=
    ⟨Finsupp.single 0 n, by simp [Finsupp.weight_single]⟩
  refine Infinite.of_injective f ?_
  intro a b h
  have h' := congrArg (fun p => p.val 0) h
  simpa [f] using h'

end MathEconLibTest.IntegerBudgetResidues
