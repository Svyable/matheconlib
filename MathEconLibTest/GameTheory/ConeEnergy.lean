/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Approachability.ConeEnergy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A strict two-stage energy control -/

@[expose] public section

namespace MathEconLibTest.GameTheory.ConeEnergy

open MathEconLib.GameTheory.Approachability
open scoped BigOperators

/-- The singleton target for the two-stage control. -/
def target : Set ℝ := {0}
/-- The cumulative sum of one nonzero and then zero gains. -/
def cumulative (n : ℕ) : ℝ := if n = 0 then 0 else 1
/-- The actual gain is one at round zero and zero thereafter. -/
def gain (n : ℕ) : ℝ := if n = 0 then 1 else 0

private theorem target_zero : (0 : ℝ) ∈ target := by simp [target]

private theorem step_eq (n : ℕ) :
    cumulative (n + 1) = cumulative n + gain n := by
  cases n <;> simp [cumulative, gain]

private theorem project_zero (s : ℝ) : ‖s - (0 : ℝ)‖ = ⨅ w : target, ‖s - w‖ := by
  have : Nonempty target := ⟨⟨0, target_zero⟩⟩
  refine le_antisymm (le_ciInf fun w ↦ ?_) ?_
  · have hw : (w : ℝ) = 0 := by simpa [target] using w.property
    rw [hw]
  · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      (⟨0, target_zero⟩ : target)

private theorem step_energy (n : ℕ) :
    (⨅ w : target, ‖cumulative (n + 1) - w‖) ^ 2 ≤
      (⨅ w : target, ‖cumulative n - w‖) ^ 2 + ‖gain n‖ ^ 2 := by
  rw [step_eq]
  apply sq_inf_norm_add_le target_zero (project_zero _)
  cases n <;> simp [cumulative, gain, Real.inner_apply]

/-- The actual two-stage energy gives the average-distance certificate one half. -/
theorem two_stage_bound :
    ∃ v ∈ target, ‖(2 : ℝ)⁻¹ • cumulative 2 - v‖ ≤ 1 / 2 := by
  have hc : Convex ℝ target := by
    simpa [target] using (convex_singleton (𝕜 := ℝ) (0 : ℝ))
  have hcl : IsClosed target := by simpa [target] using
    (isClosed_singleton : IsClosed ({0} : Set ℝ))
  have hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ target, c • k ∈ target := by
    intro c _ k hk
    have hk0 : k = 0 := by simpa [target] using hk
    simp [target, hk0]
  have henergy : (∑ n ∈ Finset.range 2, ‖gain n‖ ^ 2) = 1 := by
    norm_num [Finset.sum_range_succ, gain, Real.norm_eq_abs]
  have h := cone_average_energy_bound hc hcl target_zero hs cumulative gain
    (by simp [cumulative]) step_energy (T := 2) (by decide)
  rw [henergy, Real.sqrt_one] at h
  exact h

/-- The singleton cone has only the zero witness; the sharper bound is attained. -/
theorem two_stage_attained (v : ℝ) (hv : v ∈ target) :
    ‖(2 : ℝ)⁻¹ • cumulative 2 - v‖ = 1 / 2 := by
  have hv0 : v = 0 := by simpa [target] using hv
  norm_num [cumulative, hv0, smul_eq_mul, Real.norm_eq_abs]

/-- One half is strictly less than the uniform-radius certificate at horizon two. -/
theorem two_stage_strict : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
  have hp : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : Real.sqrt (2 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact one_div_lt_one_div_of_lt hp hlt

end MathEconLibTest.GameTheory.ConeEnergy
