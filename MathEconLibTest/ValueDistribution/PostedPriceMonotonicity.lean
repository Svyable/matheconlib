/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ValueDistribution.PostedPriceMonotonicity
public import MathEconLib.ValueDistribution.StochasticDominance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Atom-sensitive counterexample

The value distribution moves from equal masses at 1 and 3 to equal masses at
2 and 3. This is native first-order stochastic dominance, but the unique
revenue-maximizing real price falls from 3 to 2. Both two-support discrete
revenue polygons are concave: their slopes are respectively (3,-1) and (3,1).
This is the discrete polygon regularity convention, not a continuous density
or differentiable virtual-value claim.
-/

@[expose] public section
noncomputable section

open MathEconLib
open MathEconLib.ValueDistribution
open MathEconLib.SingleParameterProblem
open MeasureTheory Set
open scoped ENNReal

namespace MathEconLibTest.PostedPriceMonotonicity

/-- Equal masses at two real valuations, in the native probability-measure carrier. -/
def twoPoint (a b : ℝ) : ValueDistribution :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Atom-sensitive demand formula for the actual native distribution. -/
theorem twoPoint_demand (a b p : ℝ) :
    (twoPoint a b).probAtLeast p =
      (if p ≤ a then 1 / 2 else 0) + (if p ≤ b then 1 / 2 else 0) := by
  rw [probAtLeast, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, measureReal_def]
  change (((1 / 2 : ℝ≥0∞) • Measure.dirac a +
    (1 / 2 : ℝ≥0∞) • Measure.dirac b) (Ici p)).toReal = _
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici,
    Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
  by_cases ha : p ≤ a <;> by_cases hb : p ≤ b <;>
    norm_num [ha, hb, ENNReal.inv_two_add_inv_two]

/-- The second distribution is genuinely first-order stochastically larger. -/
theorem twoPoint_fosd :
    StochasticLE (twoPoint 1 3 : Measure ℝ) (twoPoint 2 3 : Measure ℝ) :=
  (StochasticLE.dirac_of_le (by norm_num : (1 : ℝ) ≤ 2)).smul (1 / 2) |>.add
    ((StochasticLE.refl (Measure.dirac (3 : ℝ))).smul (1 / 2))

/-- Actual zero-opportunity, zero-acquisition-cost native seller profit. -/
def atomProfit (a b p : ℝ) : ℝ :=
  (twoPoint a b).sellerProfit (postedPriceProblem a b p) 0 0

theorem atomProfit_eq (a b p : ℝ) :
    atomProfit a b p = p * ((if p ≤ a then 1 / 2 else 0) +
      (if p ≤ b then 1 / 2 else 0)) := by
  rw [atomProfit, sellerProfit_postedPriceProblem_zero, twoPoint_demand]

/-- Under the old distribution every other real price is strictly worse than three. -/
theorem low_strict {p : ℝ} (hp : p ≠ 3) : atomProfit 1 3 p < atomProfit 1 3 3 := by
  rw [atomProfit_eq, atomProfit_eq]
  by_cases h1 : p ≤ 1
  · have h3 : p ≤ 3 := by linarith
    norm_num [h1, h3]
    linarith
  · by_cases h3 : p ≤ 3
    · have hlt : p < 3 := lt_of_le_of_ne h3 hp
      norm_num [h1, h3]
      linarith
    · norm_num [h1, h3]

/-- Under the stochastically larger distribution every real price except two
is strictly worse than two. -/
theorem high_strict {p : ℝ} (hp : p ≠ 2) : atomProfit 2 3 p < atomProfit 2 3 2 := by
  rw [atomProfit_eq, atomProfit_eq]
  by_cases h2 : p ≤ 2
  · have h3 : p ≤ 3 := by linarith
    have hlt : p < 2 := lt_of_le_of_ne h2 hp
    norm_num [h2, h3]
    linarith
  · by_cases h3 : p ≤ 3
    · norm_num [h2, h3]
      linarith
    · norm_num [h2, h3]

/-- Actual unique optimum (not just an arbitrary optimizing selection). -/
theorem low_max_iff (p : ℝ) : IsMaxOn (atomProfit 1 3) Set.univ p ↔ p = 3 := by
  rw [isMaxOn_iff]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge (h 3 (Set.mem_univ _))) (low_strict hn)
  · rintro rfl q _
    by_cases hq : q = 3
    · rw [hq]
    exact (low_strict hq).le

/-- The better demand distribution changes the unique optimum to two. -/
theorem high_max_iff (p : ℝ) : IsMaxOn (atomProfit 2 3) Set.univ p ↔ p = 2 := by
  rw [isMaxOn_iff]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge (h 2 (Set.mem_univ _))) (high_strict hn)
  · rintro rfl q _
    by_cases hq : q = 2
    · rw [hq]
    exact (high_strict hq).le

/-- Demand is larger at every price, not merely the two optimal prices. -/
theorem demand_improves (p : ℝ) :
    (twoPoint 1 3).probAtLeast p ≤ (twoPoint 2 3).probAtLeast p :=
  probAtLeast_le_of_stochasticLE twoPoint_fosd p

/-- Exact gain reversal on the finite grid {2,3}. -/
theorem gain_reversal :
    atomProfit 1 3 3 - atomProfit 1 3 2 = 1 / 2 ∧
    atomProfit 2 3 3 - atomProfit 2 3 2 = -1 / 2 := by
  norm_num [atomProfit_eq]

/-- Concavity of each discrete revenue polygon at probabilities 0, 1/2, 1.
The two successive slopes are 3 and (2a-3), for a=1 or a=2.
Both are decreasing; the counterexample does not rely on an irregular
two-point revenue polygon. -/
theorem regular_slopes :
    2 * (atomProfit 1 3 1 - atomProfit 1 3 3) = -1 ∧
    2 * (atomProfit 2 3 2 - atomProfit 2 3 3) = 1 ∧
    2 * atomProfit 1 3 3 = 3 ∧ 2 * atomProfit 2 3 3 = 3 := by
  norm_num [atomProfit_eq]

/-- Two-price grid for a concrete tied-optimizer control. -/
def gridPrice (x : Bool) : ℝ := if x then 3 else 1

/-- At continuation value -1, both prices give the identical profit of one.
Native value-induced choice retains both tied prices. -/
theorem continuation_tie (x : Bool) :
    x ∈ bestPrices (fun _ : ℝ ↦ twoPoint 1 3) gridPrice id
      (fun _ ↦ 0) 1 3 Set.univ (-1) := by
  unfold bestPrices
  rw [Choice.ChoiceFunction.mem_ofValue, isMaxOn_iff]
  refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
  cases x <;> cases y <;>
    norm_num [regimeProfit, gridPrice, sellerProfit_postedPriceProblem, twoPoint_demand]

/-- At continuation value zero, only the higher price remains optimal. -/
theorem continuation_unique (x : Bool) :
    x ∈ bestPrices (fun _ : ℝ ↦ twoPoint 1 3) gridPrice id
      (fun _ ↦ 0) 1 3 Set.univ 0 ↔ x = true := by
  unfold bestPrices
  rw [Choice.ChoiceFunction.mem_ofValue, isMaxOn_iff]
  constructor
  · intro h
    cases x
    · have bad := h.2 true (Set.mem_univ _)
      norm_num [regimeProfit, gridPrice, sellerProfit_postedPriceProblem, twoPoint_demand] at bad
    · rfl
  · rintro rfl
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    cases y <;>
      norm_num [regimeProfit, gridPrice, sellerProfit_postedPriceProblem, twoPoint_demand]

end MathEconLibTest.PostedPriceMonotonicity

