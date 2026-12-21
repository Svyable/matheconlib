/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Std

/-!
# Accounting for a motherhood earnings gap

Compare a benchmark and mothers over the same pay period, including zero earnings
for nonworkers. A positive contribution means a shortfall relative to the benchmark.
Use paid hours and corresponding payroll. Both groups need workers and paid hours
to interpret the split. Hourly pay is weighted by hours, so the accounting permits
arbitrary correlation between hours and wage rates.

The three-factor Shapley decomposition averages over all six replacement orders.
The benchmark is supplied externally. The split does not establish a causal effect
of having a child, and changes in worker selection can move all three margins.
-/

@[expose] public section

namespace MathEconLibExamples.Labor.MotherhoodEarnings

/-- Employment share, hours per worker, payroll per paid hour. -/
structure Factors where
  employment : Rat
  hours : Rat
  pay : Rat

/-- Mean earnings per eligible person. -/
def earnings (a : Factors) := a.employment * a.hours * a.pay

/-- Construct factors from group totals. Use positive denominators as in payroll_identity. -/
def factors (people workers hours payroll : Rat) : Factors :=
  ⟨workers / people, hours / workers, payroll / hours⟩

/-- The product of the three observed ratios exactly recovers mean payroll. -/
theorem payroll_identity (n e h p : Rat) (hn : 0 < n) (he : 0 < e) (hh : 0 < h) :
    earnings (factors n e h p) = p / n := by
  have hn' : n ≠ 0 := by grind
  have he' : e ≠ 0 := by grind
  have hh' : h ≠ 0 := by grind
  have a := Rat.div_mul_cancel (a := e) hn'
  have b := Rat.div_mul_cancel (a := h) he'
  have c := Rat.div_mul_cancel (a := p) hh'
  have f := Rat.div_mul_cancel (a := p) hn'
  simp only [earnings, factors]
  grind

/-- The focal factor switches first and last twice each and in the middle
once for each possible predecessor. -/
def contribution (x y u v s t : Rat) :=
  (x - y) * (2 * u * s + v * s + u * t + 2 * v * t) / 6

/-- Employment contribution to the benchmark minus mothers gap. -/
def employmentGap (a b : Factors) :=
  contribution a.employment b.employment a.hours b.hours a.pay b.pay

/-- Hours contribution among employed workers. -/
def hoursGap (a b : Factors) :=
  contribution a.hours b.hours a.employment b.employment a.pay b.pay

/-- Contribution of payroll per paid hour. -/
def payGap (a b : Factors) :=
  contribution a.pay b.pay a.employment b.employment a.hours b.hours

/-- No interaction remainder is left over. -/
theorem decompose (a b : Factors) :
    earnings a - earnings b = employmentGap a b + hoursGap a b + payGap a b := by
  simp only [earnings, employmentGap, hoursGap, payGap, contribution]
  grind

/-- Reversing the comparison negates each component. -/
theorem reverse (a b : Factors) :
    employmentGap b a = -employmentGap a b ∧ hoursGap b a = -hoursGap a b ∧
    payGap b a = -payGap a b := by
  simp only [employmentGap, hoursGap, payGap, contribution]
  grind

/-- The earnings gap persists exactly when employment and hours outweigh
the offset from hourly pay. -/
theorem shortfall_iff (a b : Factors) :
    earnings b < earnings a ↔ -payGap a b < employmentGap a b + hoursGap a b := by
  have := decompose a b
  grind

/-- Synthetic weekly totals for two populations of 100 each. Mothers earn
30 per hour versus 25, yet their average weekly earnings are 260 lower. -/
theorem higher_hourly_pay :
    let a := factors 100 80 3200 80000
    let b := factors 100 60 1800 54000
    a.pay = 25 ∧ b.pay = 30 ∧ earnings a - earnings b = 260 ∧
    employmentGap a b = 575/3 ∧ hoursGap a b = 575/3 ∧ payGap a b = -370/3 := by
  decide +kernel

end MathEconLibExamples.Labor.MotherhoodEarnings
