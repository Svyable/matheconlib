/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Spatial.Gravity.FiniteSums

/-!
# Local trade balance and cross-cut expenditure

A downstream client of Feng Lin's finite weighted-sum trade equations (#1749).
Unlike world balance, a cut balance measures the financial dependence of a
region on routes outside the cut. No supply or price existence assumptions are added.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace MathEconLib.Spatial.Gravity

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
variable {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ}
  {p Y : I → ℝ} {P E : J → ℝ} {X : I → J → ℝ}

/-- Total expenditure along the routes from a finite origin set to a finite destination set. -/
noncomputable def cutSales (μI : Measure I) (μJ : Measure J) (X : I → J → ℝ)
    (s : Finset I) (t : Finset J) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, μI.real {i} * (μJ.real {j} * X i j)

/-- Nonnegative kernels and positive prices imply that every aggregate cut sale is nonnegative. -/
theorem TradeEquations.cutSales_nonneg (h : TradeEquations μI μJ K ϕ p P Y E X)
    (s : Finset I) (t : Finset J) : 0 ≤ cutSales μI μJ X s t := by
  unfold cutSales
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg ENNReal.toReal_nonneg
  apply mul_nonneg ENNReal.toReal_nonneg
  rw [h.demand]
  exact mul_nonneg (mul_nonneg (mul_nonneg (K.nonneg i j)
    (Real.rpow_nonneg (h.p_pos i).le _)) (Real.rpow_nonneg (h.P_pos j).le _))
    (h.E_pos j).le

/-- Closing every kernel route in a rectangle eliminates expenditure through it. -/
theorem TradeEquations.cutSales_eq_zero_of_closed (h : TradeEquations μI μJ K ϕ p P Y E X)
    (s : Finset I) (t : Finset J) (hclosed : ∀ i ∈ s, ∀ j ∈ t, K i j = 0) :
    cutSales μI μJ X s t = 0 := by
  unfold cutSales
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [h.demand]
  simp [sales, hclosed i hi j hj]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [MeasurableSingletonClass I] [MeasurableSingletonClass J]
variable [IsFiniteMeasure μI] [IsFiniteMeasure μJ]

/-- For arbitrary cuts, origin income plus imports equals destination expenditure plus exports.
The two sets need not be the same type. This is the exact weighted local trade ledger. -/
theorem TradeEquations.cut_balance (h : TradeEquations μI μJ K ϕ p P Y E X)
    (s : Finset I) (t : Finset J) :
    (∑ i ∈ s, μI.real {i} * Y i) + cutSales μI μJ X sᶜ t =
      (∑ j ∈ t, μJ.real {j} * E j) + cutSales μI μJ X s tᶜ := by
  have hr := ((tradeEquations_iff_weighted_sums h.elasticity_ne_zero h.p_pos h.P_pos
    h.Y_pos h.E_pos).mp h).2.2
  have hc (j : J) : E j = ∑ i, μI.real {i} * X i j := by
    rw [← (h.integral_sales_eq_expenditure j).2]
    simpa only [smul_eq_mul] using
      integral_fintype (μ := μI) (f := fun i => X i j) Integrable.of_finite
  have hrow : (∑ i ∈ s, μI.real {i} * Y i) =
      cutSales μI μJ X s t + cutSales μI μJ X s tᶜ := by
    calc
      _ = ∑ i ∈ s, ∑ j, μI.real {i} * (μJ.real {j} * X i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i, Finset.mul_sum]
      _ = ∑ i ∈ s, ((∑ j ∈ t, μI.real {i} * (μJ.real {j} * X i j)) +
          ∑ j ∈ tᶜ, μI.real {i} * (μJ.real {j} * X i j)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_add_sum_compl t _).symm
      _ = _ := by simp only [cutSales, Finset.sum_add_distrib]
  have hcol : (∑ j ∈ t, μJ.real {j} * E j) =
      cutSales μI μJ X s t + cutSales μI μJ X sᶜ t := by
    calc
      _ = ∑ j ∈ t, ∑ i, μI.real {i} * (μJ.real {j} * X i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hc j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ j ∈ t, ((∑ i ∈ s, μI.real {i} * (μJ.real {j} * X i j)) +
          ∑ i ∈ sᶜ, μI.real {i} * (μJ.real {j} * X i j)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (Finset.sum_add_sum_compl s _).symm
      _ = _ := by
        simp only [cutSales, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  rw [hrow, hcol]
  ring

/-- If no routes export from the cut, its income cannot exceed its expenditure. -/
omit [Fintype I] [DecidableEq I] in
theorem TradeEquations.income_le_expenditure_of_no_exports [Finite I]
    (h : TradeEquations μI μJ K ϕ p P Y E X) (s : Finset I) (t : Finset J)
    (hclosed : ∀ i ∈ s, ∀ j ∈ tᶜ, K i j = 0) :
    (∑ i ∈ s, μI.real {i} * Y i) ≤ ∑ j ∈ t, μJ.real {j} * E j := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have hbal := h.cut_balance s t
  rw [h.cutSales_eq_zero_of_closed s tᶜ hclosed] at hbal
  linarith [h.cutSales_nonneg sᶜ t]

/-- Closing all imports and exports forces the component's weighted incomes and expenditures
to agree. Global balance alone does not imply this requirement. -/
theorem TradeEquations.component_balance (h : TradeEquations μI μJ K ϕ p P Y E X)
    (s : Finset I) (t : Finset J) (hexport : ∀ i ∈ s, ∀ j ∈ tᶜ, K i j = 0)
    (himport : ∀ i ∈ sᶜ, ∀ j ∈ t, K i j = 0) :
    (∑ i ∈ s, μI.real {i} * Y i) = ∑ j ∈ t, μJ.real {j} * E j := by
  have hbal := h.cut_balance s t
  rw [h.cutSales_eq_zero_of_closed s tᶜ hexport,
    h.cutSales_eq_zero_of_closed sᶜ t himport] at hbal
  simpa only [add_zero] using hbal

/-- Export routes must collectively carry at least the local income surplus. -/
omit [Fintype I] [DecidableEq I] in
theorem TradeEquations.exports_ge_surplus [Finite I] (h : TradeEquations μI μJ K ϕ p P Y E X)
    (s : Finset I) (t : Finset J) :
    (∑ i ∈ s, μI.real {i} * Y i) - (∑ j ∈ t, μJ.real {j} * E j) ≤
      cutSales μI μJ X s tᶜ := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  linarith [h.cut_balance s t, h.cutSales_nonneg sᶜ t]

/-- No combination of positive prices can realize a closed cut with unequal income and
expenditure. This is a necessity certificate, not a sufficient existence condition. -/
theorem no_tradeEquations_of_component_imbalance (s : Finset I) (t : Finset J)
    (hexport : ∀ i ∈ s, ∀ j ∈ tᶜ, K i j = 0)
    (himport : ∀ i ∈ sᶜ, ∀ j ∈ t, K i j = 0)
    (himb : (∑ i ∈ s, μI.real {i} * Y i) ≠ ∑ j ∈ t, μJ.real {j} * E j) :
    ¬ TradeEquations μI μJ K ϕ p P Y E X :=
  fun h => himb (h.component_balance s t hexport himport)

end MathEconLib.Spatial.Gravity
