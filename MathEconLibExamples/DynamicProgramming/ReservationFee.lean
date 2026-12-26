/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ReservationFee
public import MathEconLibExamples.DynamicProgramming.JobSearch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paying once to accept a job or upgrade a reservoir

Both examples use discount one half. State labels are low/high for jobs and
dry/full for storage. The fee can be negative, representing a signing bonus
or installation subsidy. All amounts are synthetic.

The reservoir uses the operating values of the expanded outlet in
[the capacity example](https://github.com/matheconlib/matheconlib/pull/1338)
at an extra release payoff of two. Here those values are inputs. Waiting
operates the old outlet for one period and allows installation again tomorrow.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.OptimalStopping NNReal
open MathEconLibExamples.DynamicProgramming.JobSearch

namespace MathEconLibExamples.DynamicProgramming.ReservationFee

/-- A high offer supports a fee of four. A low offer requires a bonus of two
because waiting retains access to the same bonus on a future high offer. -/
theorem job_fee (s : Bool) :
    reservationFee job (1 / 2) discount_lt s = if s then 4 else -2 := by
  cases s
  · apply reservationFee_eq_of_fixed _ _ _ _ (fun i ↦ if i then 6 else 2)
    · funext i
      cases i <;> norm_num [bellman, withFee, waitValue, job, iid, offers,
        FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, max_def]
    · norm_num [waitValue, job, iid, offers, FinDist.expect_mixture, FinDist.expect_pure,
        smul_eq_mul]
  · apply reservationFee_eq_of_fixed _ _ _ _ (fun _ ↦ 0)
    · funext i
      cases i <;> norm_num [bellman, withFee, waitValue, job, iid, FinDist.expect_const, max_def]
    · norm_num [waitValue, job, iid, FinDist.expect_const]

/-- Old operations earn three and stay full when full. A dry reservoir earns
zero and refills with probability one half. Exit buys the expanded outlet. -/
def reservoir : Model Bool where
  exit full := if full then 15 / 2 else 5 / 2
  flow full := if full then 3 else 0
  row full := if full then FinDist.pure true else offers

private def table (x : ℝ) (full : Bool) := if full then x else x / 3

private theorem wait_table (x : ℝ) (i : Bool) :
    waitValue reservoir (1 / 2) (table x) i = if i then 3 + x / 2 else x / 3 := by
  cases i <;> norm_num [waitValue, reservoir, table, offers, FinDist.expect_mixture,
    FinDist.expect_pure, smul_eq_mul] <;> ring

/-- Waiting until refill removes all willingness to pay for installing while dry. -/
theorem reservoir_fee (s : Bool) :
    reservationFee reservoir (1 / 2) discount_lt s = if s then 3 / 2 else 0 := by
  cases s
  · apply reservationFee_eq_of_fixed _ _ _ _ (table (15 / 2))
    · funext i
      change max (reservoir.exit i - 0) (waitValue reservoir (1 / 2) _ i) = _
      rw [wait_table]
      cases i <;> norm_num [reservoir, table, max_def]
    · rw [wait_table]
      norm_num [reservoir]
  · apply reservationFee_eq_of_fixed _ _ _ _ (table 6)
    · funext i
      change max (reservoir.exit i - 3 / 2) (waitValue reservoir (1 / 2) _ i) = _
      rw [wait_table]
      cases i <;> norm_num [reservoir, table, max_def]
    · rw [wait_table]
      norm_num [reservoir]

/-- Exactly the fees for which installing only when full is optimal.
The dry and full states tie at the lower and upper endpoints respectively. -/
theorem install_when_full_iff (p : ℝ) :
    IsOptimal (withFee reservoir p) (1 / 2) discount_lt id ↔ p ∈ Set.Icc (0 : ℝ) (3 / 2) := by
  rw [isOptimal_withFee_iff]
  simp only [Bool.forall_bool, reservoir_fee, Set.mem_Icc, id_eq, Bool.false_eq_true,
    ↓reduceIte]

/-- At a fee of one quarter, installing while dry beats never installing.
Waiting optimally still beats immediate installation by one sixth. -/
theorem delay_premium :
    let M := withFee reservoir (1 / 4)
    policyValue M (1 / 2) discount_lt (fun _ ↦ false) false < M.exit false ∧
    valueFunction M (1 / 2) discount_lt false - M.exit false = 1 / 6 := by
  intro M
  have old : table 6 = policyValue M (1 / 2) discount_lt (fun _ ↦ false) := by
    apply (policy_contracts M _ discount_lt _).fixedPoint_unique
    funext i
    change waitValue reservoir (1 / 2) (table 6) i = _
    rw [wait_table]
    cases i <;> norm_num [table]
  have opt : table (29 / 4) = valueFunction M (1 / 2) discount_lt := by
    apply (contracts M _ discount_lt).fixedPoint_unique
    funext i
    change max (reservoir.exit i - 1 / 4) (waitValue reservoir (1 / 2) (table (29 / 4)) i) = _
    rw [wait_table]
    cases i <;> norm_num [reservoir, table, max_def]
  rw [← old, ← opt]
  norm_num [M, reservoir, table, withFee]

open MathEconLib.DynamicProgramming in
/-- The residual coefficient is attained at every discount. Both branches pay zero
on a one-state process. A trial table of one has residual 1 − β and price error β. -/
theorem residual_sharp (β : ℝ≥0) (hβ : β < 1) :
    let M := iid (FinDist.pure ()) 0 (fun _ ↦ 0)
    let v := fun _ : Unit ↦ (1 : ℝ)
    ‖v - StochasticBellman.bellman (feeModel M ()) β v‖ = 1 - (β : ℝ) ∧
    |M.exit () - waitValue M β v () - reservationFee M β hβ ()| = (β : ℝ) := by
  intro M v
  have he : reservationFee M β hβ () = 0 := by
    apply reservationFee_eq_of_fixed _ _ _ _ (fun _ ↦ 0)
    · funext i
      simp [M, iid, bellman, withFee, waitValue, FinDist.expect_const]
    · simp [M, iid, waitValue, FinDist.expect_const]
  rw [he, bellman_feeModel]
  have ht : v - bellman (withFee M (M.exit () - waitValue M β v ())) β v =
      fun _ ↦ 1 - (β : ℝ) := by
    funext i
    simp [M, iid, v, bellman, withFee, waitValue, FinDist.expect_const]
  rw [ht, pi_norm_const]
  simp [M, iid, waitValue, v, FinDist.expect_const, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le))]

end MathEconLibExamples.DynamicProgramming.ReservationFee
