/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.SparseClaims
public import MathEconLibExamples.GameTheory.BalancedBudget
import Mathlib.Tactic.Linarith

/-!
# Minimum external grant with a matching sparse claim

The public authority augments the grand coalition's budget. A departing group
receives its original outside option. Transfers within the agreement are unrestricted.
One collection of weights certifies the minimum against every alternative budget.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SharpGrant

open Finset BalancedBudget SparseClaims

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A single sparse certificate gives the exact cutoff for all grant proposals.
The split and the dual certificate both attain their optima. -/
theorem minimum_grant (v : Finset I → ℝ) (hv : v ∅ = 0) :
    ∃ (g : ℝ) (x : I → ℝ) (w : Finset I → ℝ),
      0 ≤ g ∧ (∑ i, x i) = v univ + g ∧ (∀ S, v S ≤ ∑ i ∈ S, x i) ∧
      Balanced w ∧ w ∅ = 0 ∧ (univ.filter fun S => 0 < w S).card ≤ Fintype.card I ∧
      claim v w = v univ + g ∧
      ∀ t : ℝ, (∃ y : I → ℝ, (∑ i, y i) = v univ + t ∧ ∀ S, v S ≤ ∑ i ∈ S, y i) ↔ g ≤ t := by
  obtain ⟨w, hw, hs, hm⟩ := sparse_max v
  have hb : Balanced w := by
    refine ⟨hw.1, fun i => ?_⟩
    simpa [col] using hw.2.2 i
  have bound (z : Finset I → ℝ) (hz : Balanced z) : ∑ S, z S * v S ≤ claim v w := by
    let a (S : Finset I) := if S = ∅ then 0 else z S
    have ha : feasible a := by
      refine ⟨fun S => ?_, by simp [a], fun i => ?_⟩
      · by_cases h : S = ∅ <;> simp [a, h, hz.1]
      · rw [← hz.2 i]
        apply sum_congr rfl
        intro S _
        by_cases h : S = ∅ <;> simp [a, h, col]
    have he : (∑ S, z S * v S) = claim v a := by
      apply sum_congr rfl
      intro S _
      by_cases h : S = ∅ <;> simp [a, h, hv]
    exact he.le.trans (hm a ha)
  obtain ⟨x, hx, hc⟩ := (budget_iff v hv (claim v w)).mpr bound
  refine ⟨claim v w - v univ, x, w, sub_nonneg.mpr ((hc univ).trans hx.le),
    by linarith, hc, hb, hw.2.1, hs, by linarith, fun t => ?_⟩
  rw [budget_iff v hv]
  constructor
  · intro h
    have h' : claim v w ≤ v univ + t := h w hb
    linarith
  · intro h z hz
    exact (bound z hz).trans (by linarith)

end MathEconLib.Examples.SharpGrant
