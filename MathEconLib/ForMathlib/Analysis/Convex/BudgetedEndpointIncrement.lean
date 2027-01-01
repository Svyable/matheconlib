/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.EndpointIncrement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared-budget endpoint reduction

Independent extension of the endpoint reduction from EnergyLib #59 and
MathEconLib #2149. Each coordinate has its own monotone convex response.
Only step widths are coupled; replacing both endpoints by the rightmost
pair preserves the width exactly. No distributional or independence model.
AI-assisted formalization.
-/

@[expose] public section

open BigOperators

namespace MathEconLib

/-- The reflected endpoint gain is concave in the width. -/
theorem concaveOn_endpointBenefit {F : ℝ → ℝ} {G : ℝ}
    (hcv : ConvexOn ℝ (Set.Icc 0 G) F) :
    ConcaveOn ℝ (Set.Icc 0 G) (fun δ ↦ F G - F (G - δ)) := by
  refine ⟨convex_Icc 0 G, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hx' : G - x ∈ Set.Icc 0 G := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hy' : G - y ∈ Set.Icc 0 G := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
  have hc := hcv.2 hx' hy' hs ht hst
  simp only [smul_eq_mul] at hc ⊢
  have h : G - (s * x + t * y) = s * (G - x) + t * (G - y) := by
    have h' := congrArg (fun z : ℝ ↦ z * G) hst
    nlinarith only [h']
  rw [h]
  have h' := congrArg (fun z : ℝ ↦ z * F G) hst
  nlinarith only [hc, h']

/-- The reflected endpoint gain is monotone in the width. -/
theorem monotoneOn_endpointBenefit {F : ℝ → ℝ} {G : ℝ}
    (hm : MonotoneOn F (Set.Icc 0 G)) :
    MonotoneOn (fun δ ↦ F G - F (G - δ)) (Set.Icc 0 G) := by
  intro x hx y hy hxy
  have hx' : G - x ∈ Set.Icc 0 G := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hy' : G - y ∈ Set.Icc 0 G := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
  exact sub_le_sub_left (hm hy' hx' (sub_le_sub_left hxy G)) _

variable {ι : Type*} [Fintype ι]

/-- Exact finite weighted shared-width budget reduction. Weights on benefits
must be nonnegative; width prices need no sign restriction for the equivalence.
Every feasible width vector is realized by its rightmost endpoint pairs. -/
theorem budgeted_endpoint_increment_iff
    {F : ι → ℝ → ℝ} {G w c : ι → ℝ} {D W : ℝ}
    (hcv : ∀ i, ConvexOn ℝ (Set.Icc 0 (G i)) (F i))
    (hm : ∀ i, MonotoneOn (F i) (Set.Icc 0 (G i)))
    (hw : ∀ i, 0 ≤ w i) :
    (∀ a b : ι → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ G i) →
      (∑ i, c i * (b i - a i)) ≤ D →
      (∑ i, w i * (F i (b i) - F i (a i))) ≤ W) ↔
    (∀ δ : ι → ℝ, (∀ i, 0 ≤ δ i ∧ δ i ≤ G i) →
      (∑ i, c i * δ i) ≤ D →
      (∑ i, w i * (F i (G i) - F i (G i - δ i))) ≤ W) := by
  constructor
  · intro h δ hδ hcost
    have he (i : ι) : G i - (G i - δ i) = δ i := by ring
    exact h (fun i ↦ G i - δ i) G
      (fun i ↦ ⟨sub_nonneg.mpr (hδ i).2, sub_le_self _ (hδ i).1, le_rfl⟩)
      (by simpa only [he] using hcost)
  · intro h a b hab hcost
    let δ : ι → ℝ := fun i ↦ b i - a i
    have hδ (i : ι) : 0 ≤ δ i ∧ δ i ≤ G i := by
      dsimp [δ]
      exact ⟨sub_nonneg.mpr (hab i).2.1,
        (sub_le_self _ (hab i).1).trans (hab i).2.2⟩
    calc
      _ ≤ ∑ i, w i * (F i (G i) - F i (G i - δ i)) := by
        apply Finset.sum_le_sum
        intro i _
        have hstep := (hcv i).sub_le_endpoint_increment (hm i) (hδ i).1
          (hab i).1 (hab i).2.1 (hab i).2.2 (le_rfl : b i - a i ≤ δ i)
        rw [max_eq_right (sub_nonneg.mpr (hδ i).2)] at hstep
        exact mul_le_mul_of_nonneg_left hstep (hw i)
      _ ≤ W := h δ hδ hcost

end MathEconLib
