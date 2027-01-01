/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.RobustSlope.Optimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sharp cost of requiring an estimate to fit the observations

A reported slope may be required to admit an explanation of the record. When the set of
feasible slopes has a gap, insisting on feasibility can double the minimax error.
The loss occurs even at an optimal four-point design.
-/

@[expose] public section

namespace RobustSlope

variable {ι : Type*} {x e : ι → ℝ} {k : ℕ} {R : ℝ}

/-- The report must itself be a possible slope whenever the data are feasible. -/
def CanSelect (x e : ι → ℝ) (k : ℕ) (R : ℝ) : Prop :=
  ∃ f : (ι → ℝ) → ℝ, ∀ y u, Fits x e k y u → Fits x e k y (f y) ∧ |f y - u| ≤ R

/-- Any choice of feasible slope loses at most a factor of two. -/
theorem CanEstimate.canSelect (h : CanEstimate x e k Set.univ R) :
    CanSelect x e k (2 * R) := by
  classical
  let f := fun y => Classical.epsilon (Fits x e k y)
  refine ⟨f, fun y u hu => ?_⟩
  have hf : Fits x e k y (f y) := Classical.epsilon_spec ⟨u, hu⟩
  have hd := canEstimate_iff_diameter.mp h y
  refine ⟨hf, abs_le.mpr ⟨?_, hd _ _ (Set.mem_univ _) (Set.mem_univ _) hf hu⟩⟩
  linarith [hd _ _ (Set.mem_univ _) (Set.mem_univ _) hu hf]

namespace Four

/-- The optimal schedule on the interval from zero to three for one bad response. -/
noncomputable def price : Fin 4 → ℝ := staircase 4 1 1

/-- A record with two isolated compatible slopes. -/
noncomputable def record (i : Fin 4) : ℝ := if i = 0 ∨ i = 3 then -4 else 0

private theorem fits_pos : Fits price (fun _ => 1) 1 record 2 := by
  refine ⟨{3}, by simp, -3, fun i hi => ?_⟩
  simp only [Finset.mem_singleton] at hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> norm_num [price, staircase, record, abs_of_neg]

private theorem fits_neg : Fits price (fun _ => 1) 1 record (-2) := by
  refine ⟨{0}, by simp, 3, fun i hi => ?_⟩
  simp only [Finset.mem_singleton] at hi
  have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl <;> norm_num [price, staircase, record, abs_of_neg]

/-- A free estimate can guarantee radius two on every record. -/
theorem estimate_two : CanEstimate price (fun _ => 1) 1 Set.univ 2 := by
  apply HasContrast.canEstimate
  rw [hasContrast_const_iff zero_lt_one zero_lt_two]
  norm_num
  exact staircase_survives (by decide) zero_le_one

/-- The two lines can each discard a different endpoint. Every explanation retains
one of the two disjoint adjacent pairs, forcing a slope of magnitude at least two. -/
theorem fits_iff_two {u : ℝ} :
    Fits price (fun _ => 1) 1 record u ↔ u = 2 ∨ u = -2 := by
  refine ⟨fun hu => ?_, by rintro (rfl | rfl); exact fits_pos; exact fits_neg⟩
  have hd := canEstimate_iff_diameter.mp estimate_two record
  obtain ⟨U, hU, hc⟩ := fits_iff.mp hu
  by_cases h : (0 : Fin 4) ∉ U ∧ (1 : Fin 4) ∉ U
  · have hl := hc 0 h.1 1 h.2
    norm_num [record, price, staircase] at hl
    left
    linarith [hd _ _ (Set.mem_univ _) (Set.mem_univ _) hu fits_neg]
  · have hright : (2 : Fin 4) ∉ U ∧ (3 : Fin 4) ∉ U := by
      have h1 : (0 : Fin 4) ∉ U → (1 : Fin 4) ∈ U := fun h0 =>
        Classical.byContradiction fun h1 => h ⟨h0, h1⟩
      have uniq := Finset.card_le_one.mp hU
      by_cases h0 : (0 : Fin 4) ∈ U
      · exact ⟨fun h2 => absurd (uniq 0 h0 2 h2) (by decide),
          fun h3 => absurd (uniq 0 h0 3 h3) (by decide)⟩
      · exact ⟨fun h2 => absurd (uniq 1 (h1 h0) 2 h2) (by decide),
          fun h3 => absurd (uniq 1 (h1 h0) 3 h3) (by decide)⟩
    have hr := hc 3 hright.2 2 hright.1
    norm_num [record, price, staircase] at hr
    right
    linarith [hd _ _ (Set.mem_univ _) (Set.mem_univ _) fits_pos hu]

/-- Best unconstrained report at this design. -/
theorem free_optimum :
    IsLeast {R | CanEstimate price (fun _ => 1) 1 Set.univ R} 2 := by
  refine ⟨estimate_two, fun R h => ?_⟩
  have hd := canEstimate_iff_diameter.mp h record _ _ (Set.mem_univ _)
    (Set.mem_univ _) fits_pos fits_neg
  linarith

/-- Best feasible report at the same design. The universal factor two is sharp. -/
theorem selection_optimum :
    IsLeast {R | CanSelect price (fun _ => 1) 1 R} 4 := by
  constructor
  · have h := estimate_two.canSelect
    norm_num at h
    exact h
  · rintro R ⟨f, hf⟩
    obtain ⟨h, hp⟩ := hf record _ fits_pos
    have hn := (hf record _ fits_neg).2
    rcases fits_iff_two.mp h with h2 | h2
    · linarith [(abs_le.mp hn).2]
    · linarith [(abs_le.mp hp).1]

end Four

end RobustSlope
