/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.OrganizationExposure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-sector organization exposure regressions

A reciprocal two-sector supply chain has half a unit of intermediate use in each
direction. A favorable integration pays a positive fee on one interface but
saves enough on the opposite interface to dominate at every final demand.
A larger integration fee reverses the organizational comparison by demand.
-/

@[expose] public section

namespace MathEconLibTest.OrganizationExposure

open Matrix
open MathEconLibExamples.Leontief
open MathEconLibExamples.Leontief.Organization
open MathEconLib.Choice.OrganizationBoundary

noncomputable def A : Matrix Bool Bool ℝ := fun i j ↦ if i = j then 0 else 1 / 2

def separate : Setoid Bool where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

def together : Setoid Bool where
  r := fun _ _ ↦ True
  iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

def g (c : ℝ) (e : Bool × Bool) : ℝ :=
  if e.1 = true ∧ e.2 = false then c else 0

def t (e : Bool × Bool) : ℝ :=
  if e.1 = false ∧ e.2 = true then 2 else 0

private theorem separate_true_false : ¬ separate.r true false := by
  change ¬ true = false
  decide

private theorem separate_false_true : ¬ separate.r false true := by
  change ¬ false = true
  decide

private theorem together_true_false : together.r true false := by
  change True
  trivial

private theorem together_false_true : together.r false true := by
  change True
  trivial

attribute [local simp] separate_true_false separate_false_true
  together_true_false together_false_true

private theorem nonneg_A (i j : Bool) : 0 ≤ A i j := by
  cases i <;> cases j <;> norm_num [A]

private theorem productive_A : Productive A := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  intro i
  cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fintype.sum_bool]

private noncomputable def plan (d : Bool → ℝ) (i : Bool) : ℝ :=
  if i then (2 * d false + 4 * d true) / 3
  else (4 * d false + 2 * d true) / 3

private theorem plan_eq (d : Bool → ℝ) : plan d = (1 - A)⁻¹ *ᵥ d := by
  apply (output_iff nonneg_A productive_A _ d).mp
  funext i
  cases i <;>
    simp [plan, A, Matrix.mulVec, dotProduct] <;> ring

private theorem gain (c : ℝ) (d : Bool → ℝ) :
    pricedCost A (g c) t separate ((1 - A)⁻¹ *ᵥ d) -
      pricedCost A (g c) t together ((1 - A)⁻¹ *ᵥ d) =
      ((2 - 2 * c) * d false + (4 - c) * d true) / 3 := by
  rw [← plan_eq, pricedCost_sub]
  simp [pairCost, A, g, t, plan, Fintype.sum_prod_type]
  ring

/-- A relationship unfavorable to integration can be outweighed for ALL demands. -/
theorem dominates_despite_costly_interface :
    pairCost (g 1) t together (true, false) > pairCost (g 1) t separate (true, false) ∧
      ∀ d : Bool → ℝ, 0 ≤ d →
        pricedCost A (g 1) t together ((1 - A)⁻¹ *ᵥ d) ≤
          pricedCost A (g 1) t separate ((1 - A)⁻¹ *ᵥ d) := by
  refine ⟨?_, ?_⟩
  · norm_num [pairCost, g, t]
  · intro d hd
    rw [← sub_nonneg, gain]
    have hh : 0 ≤ d true := hd true
    linarith

/-- The preferred boundary reverses between the two pure final-demand baskets. -/
theorem demand_reverses_preference :
    pricedCost A (g 2) t separate ((1 - A)⁻¹ *ᵥ Pi.single false 1) <
      pricedCost A (g 2) t together ((1 - A)⁻¹ *ᵥ Pi.single false 1) ∧
    pricedCost A (g 2) t together ((1 - A)⁻¹ *ᵥ Pi.single true 1) <
      pricedCost A (g 2) t separate ((1 - A)⁻¹ *ᵥ Pi.single true 1) := by
  constructor
  · rw [← sub_neg, gain]
    norm_num [Pi.single_apply]
  · rw [← sub_pos, gain]
    norm_num [Pi.single_apply]

end MathEconLibTest.OrganizationExposure
