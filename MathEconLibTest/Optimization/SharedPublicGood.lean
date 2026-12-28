/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.SharedPublicGood
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two beneficiaries, one nonrival good

Both beneficiaries have marginal value three quarters, with a unit cap, but
the good costs one per unit. No single beneficiary would buy a positive level
at full cost; together they gain one half at a level of one. A binding capacity
and an interior saturation case have exact native supporting price certificates.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.SharedPublicGood

open MathEconLib.Examples.SharedPublicGood

/-- Both agents' maximum useful service is one. -/
def cap (_ : Bool) : ℝ := 1

/-- Both agents value each useful unit at three quarters. -/
def val (_ : Bool) : ℝ := 3 / 4

/-- Serve each agent at the common provision of one. -/
def service (_ : Bool) : ℝ := 1

/-- Access price when the provision capacity is binding. -/
def access (_ : Bool) : ℝ := 3 / 4

/-- No additional cap prices are needed in this supporting certificate. -/
def saturation (_ : Bool) : ℝ := 0

theorem demo_plan : PlanFeasible 1 cap 1 service := by
  simp [PlanFeasible, cap, service]

theorem demo_prices : PriceFeasible val 1 (1 / 2) access saturation := by
  norm_num [PriceFeasible, val, access, saturation, Fintype.sum_bool]

theorem demo_welfare : welfare val 1 1 service = 1 / 2 := by
  norm_num [welfare, val, service, Fintype.sum_bool]

theorem demo_bill : bill 1 cap (1 / 2) saturation = 1 / 2 := by
  norm_num [bill, cap, saturation, Fintype.sum_bool]

/-- The matched supporting bill proves the proposed plan is globally optimal. -/
theorem demo_optimal {g : ℝ} {y : Bool → ℝ} (hx : PlanFeasible 1 cap g y) :
    welfare val 1 g y ≤ 1 / 2 := by
  exact (welfare_le_bill hx demo_prices).trans_eq demo_bill

/-- Every optimum uses the full common provision in this example. -/
theorem demo_unique_level {g : ℝ} {y : Bool → ℝ} (hx : PlanFeasible 1 cap g y)
    (hw : welfare val 1 g y = 1 / 2) : g = 1 := by
  have h := ((matching_iff_slackness hx demo_prices).mp (hw.trans demo_bill.symm)).1
  linarith only [h]

/-- Each beneficiary's own value is insufficient to justify paying the full
unit cost of any positive common provision. -/
theorem alone_loses (i : Bool) {g y : ℝ} (hg : 0 < g) (hy : y ≤ g) :
    val i * y - g < 0 := by
  unfold val
  linarith

/-- Nevertheless, the two nonrival benefits add to a strictly positive net gain. -/
theorem together_gains : 0 < welfare val 1 1 service := by rw [demo_welfare]; norm_num

/-- Different supporting prices at a slack capacity: split the unit cost evenly
and price each saturated beneficiary's cap by a quarter. -/
def accessInterior (_ : Bool) : ℝ := 1 / 2

def saturationInterior (_ : Bool) : ℝ := 1 / 4

theorem interior_plan : PlanFeasible 2 cap 1 service := by
  norm_num [PlanFeasible, cap, service]

theorem interior_prices : PriceFeasible val 1 0 accessInterior saturationInterior := by
  norm_num [PriceFeasible, val, accessInterior, saturationInterior, Fintype.sum_bool]

theorem interior_bill : bill 2 cap 0 saturationInterior = 1 / 2 := by
  norm_num [bill, cap, saturationInterior, Fintype.sum_bool]

/-- At saturation the one-sided marginal sum interval is realized, despite
slack common capacity. Access prices sum to the actual unit cost. -/
theorem interior_support :
    (∑ i : Bool, accessInterior i) = 1 ∧
      (∑ i : Bool with (1 : ℝ) < cap i, val i) ≤ 1 ∧
        (1 : ℝ) ≤ ∑ i : Bool with (1 : ℝ) ≤ cap i, val i := by
  have hslack := (matching_iff_slackness interior_plan interior_prices).mp
    (demo_welfare.trans interior_bill.symm)
  have hcanon (i : Bool) : service i = min 1 (cap i) := by norm_num [service, cap]
  refine ⟨?_, samuelson_interior_interval interior_prices hslack (by norm_num)
    (by norm_num) hcanon⟩
  simpa using samuelson_sum hslack (by norm_num)

/-- At the all-zero provision, all of the lost value is the price of idle
shared capacity in the displayed certificate. -/
theorem zero_gap : bill 1 cap (1 / 2) saturation -
    welfare val 1 0 (fun _ ↦ 0) = 1 / 2 := by
  rw [welfare_gap 1 1 (1 / 2) 0 cap val (fun _ ↦ 0) access saturation]
  norm_num [Fintype.sum_bool, cap, val, access, saturation]

end MathEconLibTest.SharedPublicGood

