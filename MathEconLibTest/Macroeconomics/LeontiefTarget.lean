/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefTarget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Capped input-output phase-I controls -/

@[expose] public section

namespace MathEconLibTest.LeontiefTarget

open MathEconLib.Optimization FiniteLP Matrix
open MathEconLibExamples.LeontiefTarget

/-- Two sectors requiring half of each other's output. -/
noncomputable def technology : Matrix Bool Bool ℝ :=
  fun i j ↦ if i = j then 0 else 1 / 2

/-- Net delivers one own unit and consumes half of the other output. -/
noncomputable def balance : Matrix Bool Bool ℝ :=
  fun i j ↦ if i = j then 1 else -1 / 2

/-- Each gross unit consumes one external resource unit. -/
def resource : Matrix Unit Bool ℝ :=
  fun _ _ ↦ 1

/-- Final delivery of three units of the second good. -/
def demand : Bool → ℝ :=
  fun i ↦ if i then 3 else 0

/-- Exact gross requirements. -/
def plan : Bool → ℝ :=
  fun i ↦ if i then 4 else 2

/-- Full target attains capacity six (rather than requiring strict slack). -/
theorem boundary_feasible : Balanced resource (fun _ ↦ 6) balance demand plan := by
  norm_num [FiniteLP.Balanced, Feasible, resource, balance, demand, plan,
    Matrix.mulVec, dotProduct, Bool.forall_bool, Fintype.sum_bool]

/-- The resource price one and zero material prices support the maximal
total gross activity of six when the target is feasible. -/
theorem boundary_supports :
    Supports resource balance (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) ∧
      dotProduct (fun _ ↦ 1) plan =
        dotProduct (fun _ : Unit ↦ 6) (fun _ ↦ 1) + dotProduct demand (fun _ ↦ 0) := by
  norm_num [Supports, resource, balance, plan, demand, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Bool.forall_bool, Fintype.sum_bool]

/-- The phase-I disjunction returns the attaining branch at the exact
capacity, since its separator is impossible. -/
theorem boundary_attained :
    ∃ y p q, Balanced resource (fun _ ↦ 6) balance demand y ∧
      Supports resource balance (fun _ ↦ 1) p q ∧
      dotProduct (fun _ ↦ 1) y =
        dotProduct (fun _ : Unit ↦ 6) p + dotProduct demand q := by
  rcases alternative (B := resource) (b := fun _ ↦ 6) (S := balance) (d := demand)
      (by intro r; norm_num) (fun _ ↦ 1)
      ⟨6, fun y hy ↦ by simpa [dotProduct] using weak_mixed hy boundary_supports.1⟩ with h | h
  · exact h
  · exact False.elim (((infeasible_iff (by intro r; norm_num)).mpr h)
      ⟨plan, boundary_feasible⟩)

/-- Exact correspondence to the native square input-output technology. -/
theorem balance_eq :
    balance = Matrix.of (fun i k ↦ (if k = i then 1 else 0) - technology i k) := by
  ext i k
  cases i <;> cases k <;> norm_num [balance, technology, Matrix.of_apply]

/-- A strict obstruction on the same two-sector network at capacity five. -/
theorem five_separator :
    Supports resource balance 0 (fun _ ↦ 1) (fun _ ↦ -2) ∧
      dotProduct (fun _ : Unit ↦ 5) (fun _ ↦ 1) +
        dotProduct demand (fun _ ↦ -2) < 0 := by
  norm_num [Supports, resource, balance, demand, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Bool.forall_bool, Fintype.sum_bool]

/-- Invoke the native phase-I alternative, not merely direct arithmetic. -/
theorem five_infeasible : ¬ ∃ x, Balanced resource (fun _ ↦ 5) balance demand x :=
  (infeasible_iff (B := resource) (b := fun _ ↦ 5) (S := balance) (d := demand)
    (by intro r; norm_num)).mpr
    ⟨fun _ ↦ 1, fun _ ↦ -2, five_separator.1, five_separator.2⟩

/-- The native Leontief corollary excludes that same target. -/
theorem leontief_five_infeasible :
    ¬ ∃ x, Feasible resource (fun _ ↦ 5) x ∧
      ∀ i, x i = (technology.mulVec x) i + demand i := by
  apply (leontief_infeasible_iff technology demand (by intro r; norm_num)).mpr
  rw [← balance_eq]
  exact ⟨fun _ ↦ 1, fun _ ↦ -2, five_separator.1, five_separator.2⟩

/-- A signed material price of minus two is valid; opposite sign fails. -/
theorem wrong_price : ¬ (dotProduct (fun _ : Unit ↦ 5) (fun _ ↦ 1) +
    dotProduct demand (fun _ ↦ 2) < 0) := by
  norm_num [dotProduct, demand, Fintype.sum_bool]

/-- A unit technology, hence identically zero net output, is feasible for
zero demand, so productivity is not a prerequisite. -/
theorem singular_zero : Balanced (0 : Matrix Unit Unit ℝ) 0 (0 : Matrix Unit Unit ℝ) 0 0 := by
  simp [FiniteLP.Balanced, Feasible]

/-- That same singular system is infeasible for positive final demand. -/
theorem singular_positive :
    ¬ ∃ x, Balanced (0 : Matrix Unit Unit ℝ) 0 (0 : Matrix Unit Unit ℝ) (fun _ ↦ 1) x := by
  apply (infeasible_iff (B := (0 : Matrix Unit Unit ℝ)) (b := 0)
    (S := (0 : Matrix Unit Unit ℝ)) (d := fun _ ↦ 1) (by intro r; norm_num)).mpr
  refine ⟨0, fun _ ↦ -1, ?_, ?_⟩
  · simp [Supports]
  · norm_num [dotProduct]

/-- Negative external capacity invalidates the zero phase-I witness. -/
theorem negative_phase_zero :
    ¬ Balanced (phaseResource (0 : Matrix Unit Unit ℝ)) (phaseCaps (fun _ ↦ -1))
      (phaseBalance (0 : Matrix Unit Unit ℝ) 0) 0 0 := by
  intro h
  have hr := h.1.2 (.inl ())
  norm_num [phaseResource, phasePlan, phaseCaps, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type] at hr

end MathEconLibTest.LeontiefTarget
