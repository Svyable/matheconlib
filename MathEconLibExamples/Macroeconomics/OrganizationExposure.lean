/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.OrganizationBoundary
public import MathEconLibExamples.Macroeconomics.LeontiefProductivity
import Mathlib.Tactic.Ring

/-!
# Demand-dependent organization boundaries in input-output economies

Use the native pair-cost model of Coase (1937), DOI 10.1111/j.1468-0335.1937.tb00002.x,
and the native Leontief output model. Each ordered input relationship incurs a
per-unit governance or transaction fee on its actual intermediate input volume.
Technology and final demand are unchanged by the comparison; neither prices
nor capacity constraints are endogenous. Costs are in common monetary units.

A finite vector of embodied interface savings answers every nonnegative final
demand comparison. A negative component is witnessed by one feasible unit demand.
This specializes #1719 to Leontief-dependent volumes, not to a new partition or
production carrier. Technique changes and double counting of retrofit cuts
(#1418, #1450, #1569) are distinct.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief.Organization

open Matrix Finset
open MathEconLib.Choice.OrganizationBoundary

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Native boundary cost evaluated at the actual intermediate volume. -/
noncomputable def pricedCost (A : Matrix I I ℝ) (g t : I × I → ℝ)
    (p : Setoid I) (x : I → ℝ) : ℝ :=
  cost (fun e ↦ g e * (A e.1 e.2 * x e.2))
    (fun e ↦ t e * (A e.1 e.2 * x e.2)) p

/-- Embodied saving from replacing p by q per unit of final demand in sector k. -/
noncomputable def demandGain (A : Matrix I I ℝ) (g t : I × I → ℝ)
    (p q : Setoid I) (k : I) : ℝ :=
  ∑ e : I × I, (pairCost g t p e - pairCost g t q e) * A e.1 e.2 *
    (1 - A)⁻¹ e.2 k

omit [DecidableEq I] in
/-- The actual paid volumes are nonnegative for nonnegative output and fee rates. -/
theorem pricedCost_nonneg (A : Matrix I I ℝ) (g t : I × I → ℝ)
    (p : Setoid I) (x : I → ℝ) (ha : ∀ i j, 0 ≤ A i j) (hx : 0 ≤ x)
    (hg : ∀ e, 0 ≤ g e) (ht : ∀ e, 0 ≤ t e) : 0 ≤ pricedCost A g t p x :=
  cost_nonneg (fun e ↦ mul_nonneg (hg e) (mul_nonneg (ha e.1 e.2) (hx e.2)))
    (fun e ↦ mul_nonneg (ht e) (mul_nonneg (ha e.1 e.2) (hx e.2))) p

omit [DecidableEq I] in
/-- Exact net saving on any fixed physical plan, charging each directed interface once. -/
theorem pricedCost_sub (A : Matrix I I ℝ) (g t : I × I → ℝ)
    (p q : Setoid I) (x : I → ℝ) :
    pricedCost A g t p x - pricedCost A g t q x =
      ∑ e : I × I, (pairCost g t p e - pairCost g t q e) * A e.1 e.2 * x e.2 := by
  classical
  unfold pricedCost cost
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hp : p.r e.1 e.2 <;> by_cases hq : q.r e.1 e.2 <;>
    simp [pairCost, hp, hq] <;> ring

/-- Physically feasible nonnegative gross output is the native productive inverse. -/
theorem feasible_output (A : Matrix I I ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hp : Productive A) (d : I → ℝ) (hd : 0 ≤ d) :
    0 ≤ (1 - A)⁻¹ *ᵥ d ∧ (1 - A)⁻¹ *ᵥ d = A *ᵥ ((1 - A)⁻¹ *ᵥ d) + d := by
  refine ⟨?_, (output_iff ha hp _ d).mpr rfl⟩
  simpa using inputs_mono ((inverse_iff ha).mp hp).2 hd

/-- Embodied interface savings are linear in final demand. -/
theorem savings_eq (A : Matrix I I ℝ) (g t : I × I → ℝ)
    (p q : Setoid I) (d : I → ℝ) :
    pricedCost A g t p ((1 - A)⁻¹ *ᵥ d) - pricedCost A g t q ((1 - A)⁻¹ *ᵥ d) =
      ∑ k, demandGain A g t p q k * d k := by
  rw [pricedCost_sub]
  calc
    _ = ∑ e : I × I, ∑ k, (pairCost g t p e - pairCost g t q e) * A e.1 e.2 *
          ((1 - A)⁻¹ e.2 k * d k) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = ∑ k, ∑ e : I × I, (pairCost g t p e - pairCost g t q e) * A e.1 e.2 *
          ((1 - A)⁻¹ e.2 k * d k) := Finset.sum_comm
    _ = _ := by
      simp only [demandGain, Finset.sum_mul]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro e _
      ring

/-- Every component of the saving vector is attained at one unit final demand. -/
theorem savings_unit (A : Matrix I I ℝ) (g t : I × I → ℝ)
    (p q : Setoid I) (k : I) :
    pricedCost A g t p ((1 - A)⁻¹ *ᵥ Pi.single k 1) -
      pricedCost A g t q ((1 - A)⁻¹ *ᵥ Pi.single k 1) = demandGain A g t p q k := by
  rw [pricedCost_sub, mulVec_single_one]
  rfl

/-- The exact certificate for a uniformly cheaper boundary over every nonnegative demand. -/
theorem all_demands_iff (A : Matrix I I ℝ) (g t : I × I → ℝ) (p q : Setoid I) :
    (∀ d : I → ℝ, 0 ≤ d →
      pricedCost A g t q ((1 - A)⁻¹ *ᵥ d) ≤ pricedCost A g t p ((1 - A)⁻¹ *ᵥ d)) ↔
      ∀ k, 0 ≤ demandGain A g t p q k := by
  constructor
  · intro h k
    have hk : (0 : I → ℝ) ≤ Pi.single k 1 := by
      intro i
      simp [Pi.single_apply]
      split <;> simp
    have hs := sub_nonneg.mpr (h (Pi.single k 1) hk)
    rwa [savings_unit] at hs
  · intro h d hd
    rw [← sub_nonneg, savings_eq]
    exact sum_nonneg fun k _ ↦ mul_nonneg (h k) (hd k)

/-- A negative embodied saving gives a physically feasible counterexample. -/
theorem unit_counterexample (A : Matrix I I ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hp : Productive A) (g t : I × I → ℝ) (p q : Setoid I) (k : I)
    (hk : demandGain A g t p q k < 0) :
    ∃ d x : I → ℝ, 0 ≤ d ∧ 0 ≤ x ∧ x = A *ᵥ x + d ∧
      pricedCost A g t p x < pricedCost A g t q x := by
  have hd : (0 : I → ℝ) ≤ Pi.single k 1 := by
    intro i
    simp [Pi.single_apply]
    split <;> simp
  have hx := feasible_output A ha hp (Pi.single k 1) hd
  refine ⟨Pi.single k 1, _, hd, hx.1, hx.2, ?_⟩
  exact sub_neg.mp ((savings_unit A g t p q k).symm ▸ hk)

end MathEconLibExamples.Leontief.Organization
