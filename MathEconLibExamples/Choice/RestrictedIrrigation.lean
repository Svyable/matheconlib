/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.RestrictedPooling
import Mathlib.Tactic.NormNum

/-!
# Regional irrigation pooling with restricted access

Two reservoirs each store one unit. Two fields each demand one unit.
Only the first reservoir can reach the fields. Every field considered
alone passes its supply test, but the joint cut leaves one unit unmet.
Connecting both reservoirs gives two units served. These are idealized,
lossless allocations, not an engineering design.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.RestrictedIrrigation

open MathEconLib.Optimization.RestrictedPooling Finset

/-- Only the first reservoir can reach either field. -/
def access (i : Bool) (_ : Bool) : Prop := i = false

theorem singleton_cuts_pass (j : Bool) :
    cutDeficit (fun _ : Bool ↦ 1) (fun _ : Bool ↦ 1) access {j} = 0 := by
  classical
  have h : neighbors access {j} = {false} := by
    ext i
    cases i <;> simp [neighbors, access]
  rw [cutDeficit, h]
  norm_num

theorem joint_cut_deficit :
    cutDeficit (fun _ : Bool ↦ 1) (fun _ : Bool ↦ 1) access univ = 1 := by
  classical
  have h : neighbors access univ = {false} := by
    ext i
    cases i <;> simp [neighbors, access]
  rw [cutDeficit, h, Fintype.sum_bool]
  norm_num

/-- The joint cut is an attaining, not just a sufficient, obstruction. -/
theorem only_one_served :
    IsGreatest {t : ℝ | ∃ f, Feasible (fun _ : Bool ↦ 1) (fun _ : Bool ↦ 1)
      access f ∧ served f = t} 1 := by
  let f : Bool → Bool → ℝ := fun i j ↦ if i = false ∧ j = false then 1 else 0
  have hf : Feasible (fun _ : Bool ↦ 1) (fun _ : Bool ↦ 1) access f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [f]
    · intro i j h
      cases i
      · exact False.elim (h rfl)
      · simp [f]
    · intro i
      rw [Fintype.sum_bool]
      cases i <;> norm_num [f]
    · intro j
      rw [Fintype.sum_bool]
      cases j <;> norm_num [f]
  refine ⟨⟨f, hf, ?_⟩, ?_⟩
  · rw [served, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    norm_num [f]
  rintro _ ⟨g, hg, rfl⟩
  have h := served_le_cut hg univ
  rw [joint_cut_deficit] at h
  norm_num [Fintype.sum_bool] at h
  exact h

/-- Under complete access the same stocks achieve both demands. -/
theorem both_served_with_access :
    IsGreatest {t : ℝ | ∃ f, Feasible (fun _ : Bool ↦ 1) (fun _ : Bool ↦ 1)
      (fun _ _ ↦ True) f ∧ served f = t} 2 := by
  simpa [Fintype.sum_bool] using complete_pooling (fun _ : Bool ↦ (1 : ℝ))
    (fun _ : Bool ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)

end MathEconLib.Examples.RestrictedIrrigation
