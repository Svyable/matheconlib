/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.InstrumentSensitivity
public import MathEconLib.Identification.LinearSensitivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp unconditional instrument sensitivity: a worked population

This is the EC1 example invited in #914. It combines the unconditional joint
moments of #1475 (following Tetsuya Kaji's suggestion) with the sharp
compatibility and identification criteria of Kaji's #1747. The four atoms
are Bo Cowgill's example with mass 1/4 and 3/4 on the two used instrument
values and zero on the third. There are three treatment levels.
The structural function remains unrestricted. These are population
bounds, not sampling uncertainty or causal identification by themselves.

This example does not extract the shared box lemma tracked separately in #1923.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.UnconditionalIVSharp

open MathEconLib.Probability MathEconLib.Identification
open DualRepresentation InstrumentSensitivity Matrix

/-- Instrument labels. Label 2 is unused. -/
def z : Fin 4 → Fin 3 := ![0, 0, 1, 1]

/-- Treatment labels. -/
def d : Fin 4 → Fin 3 := ![0, 1, 1, 2]

/-- The four-atom population. -/
def p : FinDist (Fin 4) :=
  ⟨![1 / 8, 1 / 8, 3 / 8, 3 / 8], by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

private theorem mass (i : Fin 4) : p i = ![(1:ℝ)/8, 1 / 8, 3 / 8, 3 / 8] i := rfl

/-- Unconditional treatment rows and observed moments. -/
def A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (joint p z d).mulVecLin

/-- Responses (3, -1, 1, 5) give the conditional means 1 and 3. -/
def m : Fin 3 → ℝ := moments p z ![3, -1, 1, 5]

/-- Scale the conditional moment radii by the actual instrument masses. -/
def r (a b : ℝ) : Fin 3 → ℝ := ![a / 4, 3 * b / 4, 0]

/-- The target is the difference between treatments 2 and 0. -/
def L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := total ![-1, 0, 1]

theorem A_apply (h : Fin 3 → ℝ) :
    A h = ![(h 0 + h 1)/8, 3*(h 1 + h 2)/8, 0] := by
  rw [A, mulVecLin_apply, joint_mul]
  ext i
  fin_cases i <;> norm_num [moments, mass, z, d, Fin.sum_univ_succ, Function.comp_def] <;> ring

theorem m_eq : m = ![1/4, 9/4, 0] := by
  ext i
  fin_cases i <;> norm_num [m, moments, mass, z, Fin.sum_univ_succ]

theorem L_apply (h : Fin 3 → ℝ) : L h = h 2 - h 0 := by
  simp [L, total_apply, Fin.sum_univ_three]
  ring

/-- Positive-mass rows, moments and radii are all scaled consistently.
The unused row contributes no restriction. -/
theorem fits_iff (a b : ℝ) (h : Fin 3 → ℝ) :
    (∀ i, |m i - A h i| ≤ r a b i) ↔
      |1 - (h 0 + h 1)/2| ≤ a ∧ |3 - (h 1 + h 2)/2| ≤ b := by
  rw [m_eq, A_apply]
  constructor
  · intro H
    have h₀ := H 0
    have h₁ := H 1
    norm_num [r, abs_le] at h₀ h₁
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩,
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩⟩
  · rintro ⟨h₀, h₁⟩ i
    rw [abs_le] at h₀ h₁
    fin_cases i <;> norm_num [r, abs_le] <;> constructor <;>
      linarith [h₀.1, h₀.2, h₁.1, h₁.2]

/-- The available conditional rows are consistent, even with exact moments. -/
theorem exists_fit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ h, ∀ i, |m i - A h i| ≤ r a b i := by
  refine ⟨![2, 0, 6], (fits_iff a b _).mpr ?_⟩
  norm_num
  exact ⟨ha, hb⟩

theorem dual_compatibility (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ w : Fin 3 → ℝ, (∀ h, w ⬝ᵥ A h = 0) →
      |w ⬝ᵥ m| ≤ ∑ i, |w i| * r a b i := by
  have hr : 0 ≤ r a b := by
    intro i
    fin_cases i <;> simp [r] <;> linarith
  exact (exists_abs_sub_le_iff_forall_dotProduct (A := A) (p := m) hr).mp
    (exists_fit a b ha hb)

/-- The original population multipliers represent the contrast. -/
theorem contrast_weights (h : Fin 3 → ℝ) :
    ![(-8:ℝ), 8/3, 0] ⬝ᵥ A h = L h := by
  rw [A_apply, L_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- An explicit structural function attains every point in the proposed interval. -/
theorem attainable (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 4 - 2 * (a + b) ≤ t) (hu : t ≤ 4 + 2 * (a + b)) :
    ∃ h, (∀ i, |m i - A h i| ≤ r a b i) ∧ L h = t := by
  let x := max (1-a) (3-b-t/2)
  have hx₀ : 1-a ≤ x := le_max_left _ _
  have hx₁ : x ≤ 1+a := max_le (by linarith) (by linarith)
  have hx₂ : 3-b-t/2 ≤ x := le_max_right _ _
  have hx₃ : x ≤ 3+b-t/2 := max_le (by linarith) (by linarith)
  refine ⟨![0, 2*x, t], (fits_iff a b _).mpr ?_, ?_⟩
  · norm_num [abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [L_apply]
    simp

/-- The exact identified set of the contrast, using native dual sensitivity. -/
theorem sharp_contrast (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    identifiedSet {v : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ i, |v.2 i| ≤ r a b i}
      (fun v => A v.1 + v.2) (fun v => L v.1) m =
      Set.Icc (4 - 2 * (a + b)) (4 + 2 * (a + b)) := by
  ext t
  constructor
  · intro ht
    have h := (mem_identifiedSet_box_iff (A := A) (p := m) (L := L)
      (exists_fit a b ha hb)).mp ht ![-8, 8/3, 0] contrast_weights
    rw [m_eq] at h
    norm_num [dotProduct, Fin.sum_univ_three, r, abs_le] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨h, hh, ht⟩ := attainable a b t ha hb hl hu
    exact mem_identifiedSet.mpr ⟨(h, m - A h), hh, add_sub_cancel _ _, ht⟩

/-- Exact moments leave the first structural coordinate unrestricted. The
unused label must not impose a fictitious conditional moment on that coordinate. -/
theorem unused_coordinate (t : ℝ) : ∃ h : Fin 3 → ℝ, A h = m ∧ h 0 = t := by
  refine ⟨![t, 2-t, 4+t], ?_, by simp⟩
  rw [A_apply, m_eq]
  ext i
  fin_cases i <;> simp <;> ring

end MathEconLib.Examples.Econometrics.UnconditionalIVSharp
