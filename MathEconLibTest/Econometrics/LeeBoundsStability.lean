/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-! Exact transport bounds on signed two-point payoffs. -/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability

private def d : FinDist Bool := FinDist.uniform
private def zeroPayoff (_ : Bool) : ℝ := 0
private def down (a : Bool) : ℝ := if a then 0 else -2
private def up (a : Bool) : ℝ := if a then 0 else 2

private theorem map_id_eq : d.map id = d := by
  apply FinDist.ext
  intro a
  rw [FinDist.pmf_eq_coe, FinDist.map_apply, FinDist.pmf_eq_coe]
  rw [Finset.sum_filter, Fintype.sum_bool]
  cases a <;> simp

private theorem bottom_zero : d.bottomMass zeroPayoff (1 / 2) = 0 := by
  rw [d.bottomMass_cutoff_eq zeroPayoff (t := 0)]
  · norm_num [zeroPayoff, FinDist.expect_eq_sum, Fintype.sum_bool]
  all_goals
    rw [FinDist.probEvent_eq_sum_ite]
    norm_num [zeroPayoff, d, FinDist.uniform_pmf, Fintype.sum_bool]

private theorem bottom_down : d.bottomMass down (1 / 2) = -1 := by
  rw [d.bottomMass_cutoff_eq down (t := 0)]
  · norm_num [down, d, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]
  all_goals
    rw [FinDist.probEvent_eq_sum_ite]
    norm_num [down, d, FinDist.uniform_pmf, Fintype.sum_bool]

private theorem bottom_up : d.bottomMass up (1 / 2) = 0 := by
  rw [d.bottomMass_cutoff_eq up (t := 0)]
  · norm_num [up, FinDist.expect_eq_sum, Fintype.sum_bool]
  all_goals
    rw [FinDist.probEvent_eq_sum_ite]
    norm_num [up, d, FinDist.uniform_pmf, Fintype.sum_bool]

/-- The lower endpoint factor 1/p is attained at p=1/2, including signed payoffs. -/
example :
    |(d.map id).bottomMass zeroPayoff (1 / 2) / (1 / 2 : ℝ) -
      (d.map id).bottomMass down (1 / 2) / (1 / 2 : ℝ)| =
      d.expect (fun a => |zeroPayoff a - down a|) / (1 / 2 : ℝ) := by
  rw [map_id_eq, bottom_zero, bottom_down]
  norm_num [zeroPayoff, down, d, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    Fintype.sum_bool, smul_eq_mul]

/-- The upper endpoint attains the same factor, not a factor of twice as much. -/
example :
    |((d.map id).expect zeroPayoff - (d.map id).bottomMass zeroPayoff (1 / 2)) / (1 / 2 : ℝ) -
      ((d.map id).expect up - (d.map id).bottomMass up (1 / 2)) / (1 / 2 : ℝ)| =
      d.expect (fun a => |zeroPayoff a - up a|) / (1 / 2 : ℝ) := by
  rw [map_id_eq, bottom_zero, bottom_up]
  norm_num [zeroPayoff, up, d, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    Fintype.sum_bool, smul_eq_mul]

example :
    |(d.map id).bottomMass zeroPayoff (1 / 2) / (1 / 2 : ℝ) -
      (d.map id).bottomMass down (1 / 2) / (1 / 2 : ℝ)| ≤
      d.expect (fun a => |zeroPayoff a - down a|) / (1 / 2 : ℝ) :=
  (FinDist.trimmed_means_transport d id id zeroPayoff down (by constructor <;> norm_num)).1
