/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-! Dispatcher-specialist workload and per-visit price controls. -/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Probability.FinDist.Referral
open MathEconLib.Examples.ReferralOccupation
open Matrix

private noncomputable def route (i : Bool) : FinDist Bool := FinDist.pure (!i)

private noncomputable def forwardRate (i : Bool) : ℝ := if i then 1 / 2 else 1

private theorem rateBounds (i : Bool) : forwardRate i ∈ Set.Icc (0 : ℝ) 1 := by
  cases i <;> norm_num [forwardRate]

private def workload (i : Bool) : ℝ := if i then 3 else 4

private theorem workload_eq (i : Bool) :
    workload i = 1 + transfer route forwardRate workload i := by
  cases i <;> norm_num [workload, transfer, route, forwardRate, FinDist.expect_pure]

private theorem hn : NoTrap route forwardRate :=
  (noTrap_iff_unit route forwardRate rateBounds).mpr ⟨workload, workload_eq⟩

example : workload false = 4 ∧ workload true = 3 := by
  norm_num [workload]

example : (1 - referralMatrix route forwardRate)⁻¹ *ᵥ (1 : Bool → ℝ) = workload := by
  symm
  apply (solution_iff_inverse route forwardRate rateBounds hn workload 1).mp
  exact workload_eq

private def priced (i : Bool) : ℝ := if i then 12 else 14
private def price (i : Bool) : ℝ := if i then 5 else 2

private theorem priced_eq (i : Bool) :
    priced i = price i + transfer route forwardRate priced i := by
  cases i <;> norm_num [priced, price, transfer, route, forwardRate, FinDist.expect_pure]

example : (1 - referralMatrix route forwardRate)⁻¹ *ᵥ price = priced := by
  symm
  exact (solution_iff_inverse route forwardRate rateBounds hn priced price).mp priced_eq

private theorem weightedRate :
    transfer route forwardRate workload ≤ (3 / 4 : ℝ) • workload := by
  intro i
  cases i <;>
    norm_num [transfer, forwardRate, route, FinDist.expect_pure, workload, Pi.smul_apply,
      smul_eq_mul]

example (n : ℕ) :
    |priced false - occupation route forwardRate price n false| ≤ 5 * (3 / 4 : ℝ) ^ n * 4 := by
  simpa [workload] using residual_abs_le route forwardRate rateBounds hn
    (B := 5) (q := 3 / 4) (by norm_num) (by norm_num) workload_eq weightedRate priced_eq
    (fun i => by cases i <;> norm_num [price]) n false

example (n : ℕ) :
    propagate route forwardRate n 1 true ≤ (3 / 4 : ℝ) ^ n * 3 := by
  simpa [workload] using survival_le route forwardRate rateBounds hn (q := 3 / 4)
    (by norm_num) workload_eq weightedRate n true

example : MathEconLibExamples.Leontief.Productive (referralMatrix route forwardRate) :=
  (noTrap_iff_productive route forwardRate rateBounds).mp hn
