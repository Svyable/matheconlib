/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Macroeconomics.LeontiefCapTargets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # One-sector cap target, exact failing row and zero-demand boundary -/

set_option linter.privateModule false

noncomputable section

open Matrix MathEconLibExamples.Leontief MathEconLibExamples.Leontief.CapTargets

namespace MathEconLibTest.LeontiefCapTargets

private def A0 : Matrix Unit Unit ℝ := 0
private def B0 : Matrix Unit Unit ℝ := 1
private def d0 : Unit → ℝ := fun _ => 1
private def u0 : Unit → ℝ := fun _ => 2
private def c0 : Unit → ℝ := fun _ => 3

private theorem ha : ∀ i j, 0 ≤ A0 i j := by
  intro i j
  simp [A0]

private theorem hp : Productive A0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro i
    norm_num
  · intro i
    simp [A0]

private theorem hb : ∀ r i, 0 ≤ B0 r i := by
  intro r i
  cases r
  cases i
  simp [B0]

private theorem hd : 0 ≤ d0 := fun _ => by norm_num [d0]
private theorem hu : 0 ≤ u0 := fun _ => by norm_num [u0]
private theorem hc : 0 ≤ c0 := fun _ => by norm_num [c0]

private theorem req (j : Unit ⊕ Unit) : need A0 B0 d0 j = 1 := by
  cases j <;> simp [need, A0, B0, d0]

/-- Exactly two units can be delivered; the resource cap is slack. -/
theorem scale_iff {λ : ℝ} (hλ : 0 ≤ λ) :
    feasible A0 B0 (λ • d0) u0 c0 ↔ λ ≤ 2 := by
  rw [scale_feasible_iff ha hp hb hd hλ]
  constructor
  · intro h
    simpa [req, cap, u0] using h (.inl ())
  · intro h j
    cases j with
    | inl i => simpa [req, cap, u0]
    | inr r =>
      simp [req, cap, c0]
      linarith

theorem two_attained : feasible A0 B0 ((2 : ℝ) • d0) u0 c0 :=
  (scale_iff (by norm_num)).mpr le_rfl

theorem three_infeasible : ¬ feasible A0 B0 ((3 : ℝ) • d0) u0 c0 := by
  rw [scale_iff (by norm_num)]
  norm_num

/-- The explicit output row rejects three, not the resource cap. -/
theorem three_failing_row :
    cap u0 c0 (.inl ()) < need A0 B0 ((3 : ℝ) • d0) (.inl ()) := by
  rw [need_smul, req]
  norm_num [cap, u0]

theorem zero_demand_unbounded {λ : ℝ} (hλ : 0 ≤ λ) :
    feasible A0 B0 (λ • (0 : Unit → ℝ)) u0 c0 := by
  apply zero_requirements_unbounded ha hp hb (le_refl (0 : Unit → ℝ)) hu hc _ hλ
  intro j
  cases j <;> simp [need]

end MathEconLibTest.LeontiefCapTargets
