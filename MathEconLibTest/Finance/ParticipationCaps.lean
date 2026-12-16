/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Finance.ParticipationCaps
public import Mathlib.Algebra.BigOperators.Fin

/-! API pins and worked applications for optimal liquidation under participation caps.

The first application has two periods with impact coefficients `1` and `2`, slack caps, and a
target of `3` shares. The shadow price `2` certifies the optimal schedule `(2, 1)` at cost `6`;
uniform slicing `(3/2, 3/2)` costs `27/4` and is not optimal. The second application has three
periods where the first cap binds: the shadow price `4` certifies `(1, 2, 2)`, while both uniform
slicing and the uncapped inverse-impact split break the cap. -/

@[expose] public noncomputable section

namespace MathEconLibTest.Finance.ParticipationCaps

open MathEconLib.Finance.ParticipationCaps

/-! ### API pins -/

#check @impactCost_sub_impactCost_eq
#check @isOptimalSchedule_clippedSchedule
#check @exists_isFeasibleSchedule_iff
#check @isOptimalSchedule_iff
#check @existsUnique_isOptimalSchedule
#check @not_isOptimalSchedule_const
#check @isOptimalSchedule_vwap

/-! ### Two periods: uniform slicing loses -/

section TwoPeriods

/-- Impact coefficients `(1, 2)`. -/
def η₂ : Fin 2 → ℝ := ![1, 2]

/-- Caps `(3, 3)`, slack at the optimum. -/
def c₂ : Fin 2 → ℝ := ![3, 3]

theorem η₂_pos : ∀ k, 0 < η₂ k := by
  intro k; fin_cases k <;> norm_num [η₂]

theorem c₂_nonneg : ∀ k, 0 ≤ c₂ k := by
  intro k; fin_cases k <;> norm_num [c₂]

theorem clippedSchedule_two : clippedSchedule η₂ c₂ 2 = ![2, 1] := by
  funext k; fin_cases k <;> norm_num [clippedSchedule_apply, η₂, c₂]

theorem sum_clippedSchedule_two : ∑ k, clippedSchedule η₂ c₂ 2 k = 3 := by
  rw [clippedSchedule_two, Fin.sum_univ_two]; norm_num

/-- The shadow price `2` certifies that `(2, 1)` is optimal. -/
theorem isOptimalSchedule_two : IsOptimalSchedule η₂ c₂ 3 ![2, 1] := by
  rw [← clippedSchedule_two]
  exact isOptimalSchedule_clippedSchedule η₂_pos c₂_nonneg (by norm_num) sum_clippedSchedule_two

theorem impactCost_optimal_two : impactCost η₂ ![2, 1] = 6 := by
  norm_num [impactCost, Fin.sum_univ_two, η₂]

theorem impactCost_uniform_two : impactCost η₂ (fun _ ↦ 3 / 2) = 27 / 4 := by
  norm_num [impactCost, Fin.sum_univ_two, η₂]

/-- Uniform slicing is not optimal. -/
theorem not_isOptimalSchedule_uniform_two : ¬ IsOptimalSchedule η₂ c₂ 3 (fun _ ↦ 3 / 2) :=
  not_isOptimalSchedule_const η₂_pos c₂_nonneg (by norm_num)
    (by norm_num [Fin.sum_univ_two, c₂]) (by norm_num) (i := 0) (j := 1)
    (by norm_num [c₂]) (by norm_num [c₂]) (by norm_num [η₂])

/-- The exact loss of uniform slicing, read off the loss identity: `3/4`. -/
theorem uniform_loss_two :
    impactCost η₂ (fun _ ↦ 3 / 2) - impactCost η₂ ![2, 1] = 3 / 4 := by
  rw [impactCost_uniform_two, impactCost_optimal_two]; norm_num

/-- The unique optimum is `(2, 1)`. -/
example : ∀ v, IsOptimalSchedule η₂ c₂ 3 v → v = ![2, 1] := by
  intro v hv
  obtain ⟨w, -, hw⟩ := existsUnique_isOptimalSchedule η₂_pos c₂_nonneg (X := 3) (by norm_num)
    (by norm_num [Fin.sum_univ_two, c₂])
  exact (hw v hv).trans (hw _ isOptimalSchedule_two).symm

end TwoPeriods

/-! ### Three periods: a binding participation cap -/

section ThreePeriods

/-- Impact coefficients `(1, 2, 2)`. -/
def η₃ : Fin 3 → ℝ := ![1, 2, 2]

/-- The first period's cap is `1`; the others are slack. -/
def c₃ : Fin 3 → ℝ := ![1, 10, 10]

theorem η₃_pos : ∀ k, 0 < η₃ k := by
  intro k; fin_cases k <;> norm_num [η₃]

theorem c₃_nonneg : ∀ k, 0 ≤ c₃ k := by
  intro k; fin_cases k <;> norm_num [c₃]

theorem clippedSchedule_three : clippedSchedule η₃ c₃ 4 = ![1, 2, 2] := by
  funext k; fin_cases k <;> norm_num [clippedSchedule_apply, η₃, c₃]

/-- The shadow price `4` certifies that `(1, 2, 2)` is optimal; the cap binds in period `0`. -/
theorem isOptimalSchedule_three : IsOptimalSchedule η₃ c₃ 5 ![1, 2, 2] := by
  rw [← clippedSchedule_three]
  refine isOptimalSchedule_clippedSchedule η₃_pos c₃_nonneg (by norm_num) ?_
  rw [clippedSchedule_three, Fin.sum_univ_three]; norm_num

theorem impactCost_optimal_three : impactCost η₃ ![1, 2, 2] = 17 := by
  norm_num [impactCost, Fin.sum_univ_three, η₃]

/-- Uniform slicing breaks the binding cap. -/
theorem not_isFeasibleSchedule_uniform_three :
    ¬ IsFeasibleSchedule c₃ 5 (fun _ ↦ 5 / 3) := by
  rintro ⟨-, hcap, -⟩
  have := hcap 0
  norm_num [c₃] at this

/-- The uncapped inverse-impact split `(5/2, 5/4, 5/4)` also breaks the binding cap. -/
theorem not_isFeasibleSchedule_uncapped_three :
    ¬ IsFeasibleSchedule c₃ 5 ![5 / 2, 5 / 4, 5 / 4] := by
  rintro ⟨-, hcap, -⟩
  have := hcap 0
  norm_num [c₃] at this

end ThreePeriods

/-! ### Volume-proportional impact -/

/-- With impact `1 / V k`, volumes `(1, 3)`, participation rate `1/2` and target `2`, the optimum
trades half of each period's volume: VWAP. -/
example : IsOptimalSchedule (fun k ↦ 1 / (![1, 3] : Fin 2 → ℝ) k)
    (fun k ↦ 1 / 2 * (![1, 3] : Fin 2 → ℝ) k) 2
    (fun k ↦ 2 / (∑ j, (![1, 3] : Fin 2 → ℝ) j) * (![1, 3] : Fin 2 → ℝ) k) :=
  isOptimalSchedule_vwap (fun k ↦ by fin_cases k <;> norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_two])

#print axioms isOptimalSchedule_iff
#print axioms existsUnique_isOptimalSchedule
#print axioms isOptimalSchedule_vwap
#print axioms isOptimalSchedule_two
#print axioms not_isOptimalSchedule_uniform_two
#print axioms isOptimalSchedule_three

end MathEconLibTest.Finance.ParticipationCaps

end
