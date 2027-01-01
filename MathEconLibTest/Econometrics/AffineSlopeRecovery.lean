/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Econometrics.ContaminatedSlopeRecovery
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checks for affine slope recovery -/

-- All checks use local fixtures and anonymous examples.
set_option linter.privateModule false

namespace MathEconLib.Examples.Econometrics.AffineSlopeRecovery

-- Three rows with first stages 0, 2, 5 and error bounds 9, 1, 2.
private def stage : Option Bool → ℝ
  | none => 0
  | some false => 2
  | some true => 5

private def radius : Option Bool → ℝ
  | none => 9
  | some false => 1
  | some true => 2

-- The most widely separated pair costs 11/5. The other two rows attain one.
example (R : ℝ) :
    (∃ δ : (Option Bool → ℝ) → ℝ, ∀ (d : Option Bool → ℝ) (a b : ℝ),
      (∀ i, |d i - (a + b * stage i)| ≤ radius i) → |δ d - b| ≤ R) ↔ 1 ≤ R := by
  have hr : ∀ i, 0 ≤ radius i := by
    rintro (_ | (_ | _)) <;> norm_num [radius]
  rw [exists_decoder_iff hr]
  constructor
  · rintro ⟨(_ | (_ | _)), (_ | (_ | _)), hij, h⟩ <;>
      norm_num [stage] at hij <;> norm_num [stage, radius] at h <;> linarith only [h]
  · intro h
    refine ⟨some false, some true, by norm_num [stage], ?_⟩
    norm_num [stage, radius]
    linarith only [h]

-- Flat first stages cannot identify the slope under any finite tolerance,
-- even when observations are error-free. This includes an empty design.
example {ι : Type*} [Finite ι] (x R : ℝ) :
    ¬ ∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ),
      (∀ i, |d i - (a + b * x)| ≤ 0) → |δ d - b| ≤ R := by
  rw [exists_decoder_iff (x := fun _ : ι ↦ x) (r := fun _ ↦ 0) (fun _ ↦ le_rfl)]
  simp

-- Two different exact rows attain tolerance zero regardless of the remaining noise.
example {ι : Type*} [Finite ι] {x r : ι → ℝ} {i j : ι} (hr : ∀ k, 0 ≤ r k)
    (hij : x i < x j) (hi : r i = 0) (hj : r j = 0) :
    ∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ),
      (∀ k, |d k - (a + b * x k)| ≤ r k) → |δ d - b| ≤ 0 :=
  (exists_decoder_iff hr).mpr ⟨i, j, hij, by simp [hi, hj]⟩

-- Each candidate set can have informative rows, yet if their common rows all have
-- the same first stage, no estimator has a finite guarantee even with exact data.
example {ι : Type*} [Finite ι] {x : ι → ℝ} {𝒮 : Set (Set ι)} {S T : Set ι} {R : ℝ}
    (hR : 0 ≤ R) (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (c : ℝ) (h : ∀ i ∈ S ∩ T, x i = c) :
    ¬ ∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ), ∀ U ∈ 𝒮,
      (∀ i ∈ U, |d i - (a + b * x i)| ≤ 0) → |δ d - b| ≤ R := by
  intro hd
  obtain ⟨i, hi, j, hj, hij, -⟩ :=
    (exists_robust_decoder_iff (x := x) (r := fun _ ↦ 0) (fun _ ↦ le_rfl) hR).mp hd S hS T hT
  exact hij.ne ((h i hi).trans (h j hj).symm)

end MathEconLib.Examples.Econometrics.AffineSlopeRecovery
