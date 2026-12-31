/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.ActivityEfficiency
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Efficiency and supporting prices separate for indivisible activity menus,
and zero output weights do not certify strong efficiency even in a linear technology. -/

@[expose] public noncomputable section

namespace MathEconLibTest.ActivityEfficiency

open Matrix MathEconLibExamples.ActivityEfficiency MathEconLib.Optimization.FiniteLP

/-- Three indivisible plans: the intermediate point is below the convex hull's frontier. -/
def outcome (i : Fin 3) (j : Bool) : ℝ :=
  if i = 0 then (if j then 3 else 0)
  else if i = 1 then 1 else (if j then 0 else 3)

theorem middle_efficient (i : Fin 3) (h : ∀ j, outcome 1 j ≤ outcome i j) :
    ¬ ∃ j, outcome 1 j < outcome i j := by
  fin_cases i
  · have h0 := h false
    norm_num [outcome] at h0
  · intro ⟨j, hj⟩
    exact (lt_irrefl _) hj
  · have h0 := h true
    norm_num [outcome] at h0

theorem middle_unsupported :
    ¬ ∃ q : Bool → ℝ, (∀ j, 0 ≤ q j) ∧ (∃ j, 0 < q j) ∧
      ∀ i, dotProduct (outcome i) q ≤ dotProduct (outcome 1) q := by
  rintro ⟨q, hq, ⟨j, hj⟩, hs⟩
  have h0 := hs 0
  have h2 := hs 2
  simp [dotProduct, Fintype.univ_bool, outcome] at h0 h2
  cases j <;> linarith [hq false, hq true]

/-- One bounded nonnegative activity, delivering only the second output. -/
def capacity : Matrix Unit Unit ℝ := fun _ _ => 1

/-- Resource allowance one. -/
def allowance : Unit → ℝ := fun _ => 1

/-- The first output is constant zero; the second equals the activity level. -/
def technology : Matrix Bool Unit ℝ := fun j _ => if j then 1 else 0

theorem feasible_iff (x : Unit → ℝ) :
    Feasible capacity allowance x ↔ 0 ≤ x () ∧ x () ≤ 1 := by
  simp [Feasible, capacity, allowance, mulVec, dotProduct]
  intro _
  exact ⟨fun h => h (), fun h i => by cases i; exact h⟩

theorem outcomes (x : Unit → ℝ) :
    (technology *ᵥ x) false = 0 ∧ (technology *ᵥ x) true = x () := by
  simp [technology, mulVec, dotProduct]

/-- A nonzero price vector ignoring the expanding output supports the idle plan. -/
theorem idle_weakly_supported :
    ∃ q : Bool → ℝ, (∀ j, 0 ≤ q j) ∧ (∃ j, 0 < q j) ∧
      ∀ y, Feasible capacity allowance y →
        dotProduct (technology *ᵥ y) q ≤ dotProduct (technology *ᵥ (0 : Unit → ℝ)) q := by
  let q : Bool → ℝ := fun j => if j then 0 else 1
  refine ⟨q, ?_, ⟨false, by norm_num [q]⟩, ?_⟩
  · intro j
    cases j <;> norm_num [q]
  · intro y _
    simp [dotProduct, Fintype.univ_bool, outcomes, q]

theorem idle_weak_efficient :
    ∀ y, Feasible capacity allowance y →
      ¬ ∀ j, (technology *ᵥ (0 : Unit → ℝ)) j < (technology *ᵥ y) j :=
  (weak_efficient_iff capacity allowance technology
    ((feasible_iff 0).mpr (by norm_num))).mpr idle_weakly_supported

theorem idle_strictly_dominated :
    ∃ y, Feasible capacity allowance y ∧
      (∀ j, (technology *ᵥ (0 : Unit → ℝ)) j ≤ (technology *ᵥ y) j) ∧
      ∃ j, (technology *ᵥ (0 : Unit → ℝ)) j < (technology *ᵥ y) j := by
  refine ⟨fun _ => 1, (feasible_iff _).mpr (by norm_num), ?_, true, ?_⟩
  · intro j
    cases j <;> norm_num [outcomes]
  · norm_num [outcomes]

/-- Full production is strongly efficient, using strictly positive prices. -/
theorem full_strong_efficient :
    ∀ y, Feasible capacity allowance y →
      (∀ j, (technology *ᵥ (fun (_ : Unit) => (1 : ℝ))) j ≤ (technology *ᵥ y) j) →
      ¬ ∃ j, (technology *ᵥ (fun (_ : Unit) => (1 : ℝ))) j < (technology *ᵥ y) j := by
  apply (strong_efficient_iff capacity allowance technology
    ((feasible_iff (fun _ => 1)).mpr (by norm_num))).mpr
  refine ⟨fun _ => 1, fun _ => zero_lt_one, fun y hy => ?_⟩
  have h := ((feasible_iff y).mp hy).2
  simpa [dotProduct, Fintype.univ_bool, outcomes] using h

end MathEconLibTest.ActivityEfficiency
