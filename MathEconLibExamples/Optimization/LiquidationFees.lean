/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsackAffine
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Liquidation with period-specific per-share charges

A trader must sell a fixed order of `1` share over two periods. The trader is risk-neutral and pays
expected temporary impact `η k * (v k) ^ 2` plus a known per-share charge `b k * v k` for selling
`v k` shares in period `k`, with `η = (1, 1)`, charges `b = (0, 4)`, and participation caps
`c = (2, 2)`. This is the affine-quadratic capped allocation of `QuadraticKnapsackAffine`.

The multiplier `θ = 2` certifies the schedule `(1, 0)` at cost `1` (`schedule_isAffineOptimal`);
the second period's charge `4` exceeds the common marginal cost `2`, so it stays unused, and no
other schedule is optimal (`eq_schedule_of_isAffineOptimal`).

The even split `(1/2, 1/2)` costs `5/2`. The exact cost-gap identity
`affineCost_sub_affineCost_eq` splits the gap `3/2` into `1/2` from squared distance and `1` from
the unused period's lower bound (`split_gap`).

A period with a zero cap stays at zero, and with no periods only the empty order is feasible
(`zeroCap_isAffineOptimal`, `empty_existsUnique`).

The deterministic schedule for a fixed sell order uses linear temporary impact plus period-specific
charges, as in Almgren and Chriss (2001, §1.5) with per-period charges and caps; risk aversion,
permanent and transient impact, and price dynamics are not modeled.

## References

Robert Almgren and Neil Chriss (2001), *Optimal execution of portfolio transactions*,
*Journal of Risk* **3**(2), 5–39.
[DOI: 10.21314/JOR.2001.041](https://doi.org/10.21314/JOR.2001.041).
-/

@[expose] public noncomputable section

namespace MathEconLib.LiquidationFeesExample

open QuadraticKnapsack

/-- Temporary-impact coefficients of the two periods. -/
def impact : Fin 2 → ℝ := ![1, 1]

/-- Per-share charges of the two periods. -/
def charge : Fin 2 → ℝ := ![0, 4]

/-- Participation caps of the two periods. -/
def caps : Fin 2 → ℝ := ![2, 2]

/-- The optimal schedule. -/
def schedule : Fin 2 → ℝ := ![1, 0]

/-- The even split. -/
def split : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem impact_pos : ∀ k, 0 < impact k := by
  intro k; fin_cases k <;> norm_num [impact]

theorem caps_nonneg : ∀ k, 0 ≤ caps k := by
  intro k; fin_cases k <;> norm_num [caps]

theorem clippedAffine_two : clippedAffine impact charge caps 2 = schedule := by
  funext k; fin_cases k <;> norm_num [clippedAffine_apply, impact, charge, caps, schedule]

theorem sum_schedule : ∑ k, schedule k = 1 := by
  norm_num [schedule, Fin.sum_univ_two]

/-- The multiplier `2` certifies that `(1, 0)` is optimal. -/
theorem schedule_isAffineOptimal : IsAffineOptimal impact charge caps 1 schedule := by
  rw [← clippedAffine_two]
  exact isAffineOptimal_clippedAffine impact_pos caps_nonneg (clippedAffine_two ▸ sum_schedule)

/-- `(1, 0)` is the only optimal schedule. -/
theorem eq_schedule_of_isAffineOptimal {v : Fin 2 → ℝ}
    (hv : IsAffineOptimal impact charge caps 1 v) : v = schedule := by
  obtain ⟨w, -, hw⟩ := existsUnique_isAffineOptimal (b := charge) impact_pos caps_nonneg
    (X := 1) (by norm_num) (by norm_num [caps, Fin.sum_univ_two])
  exact (hw v hv).trans (hw schedule schedule_isAffineOptimal).symm

theorem affineCost_schedule : affineCost impact charge schedule = 1 := by
  norm_num [affineCost, Fin.sum_univ_two, impact, charge, schedule]

theorem split_isFeasible : IsFeasible caps 1 split := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · fin_cases k <;> norm_num [split]
  · fin_cases k <;> norm_num [split, caps]
  · norm_num [split, Fin.sum_univ_two]

theorem affineCost_split : affineCost impact charge split = 5 / 2 := by
  norm_num [affineCost, Fin.sum_univ_two, impact, charge, split]

/-- **The certificate at work.** The gap `3/2` is `1/2` from squared distance plus `1` from the
unused period's lower bound, read off the exact cost-gap identity at multiplier `2`. -/
theorem split_gap :
    affineCost impact charge split - affineCost impact charge schedule = 3 / 2 ∧
      ∑ k, impact k * (split k - schedule k) ^ 2 = 1 / 2 ∧
      ∑ k, (2 * impact k * schedule k + charge k - 2) * (split k - schedule k) = 1 := by
  have hid := affineCost_sub_affineCost_eq impact charge schedule split 2
    (split_isFeasible.2.2.trans sum_schedule.symm)
  have hsq : ∑ k, impact k * (split k - schedule k) ^ 2 = 1 / 2 := by
    norm_num [Fin.sum_univ_two, impact, split, schedule]
  have hmul : ∑ k, (2 * impact k * schedule k + charge k - 2) * (split k - schedule k) = 1 := by
    norm_num [Fin.sum_univ_two, impact, charge, split, schedule]
  exact ⟨by rw [hid, hsq, hmul]; norm_num, hsq, hmul⟩

/-- A period with a zero cap stays at zero: with caps `(2, 0)` the whole order goes to the first
period, certified by the multiplier `2`. -/
theorem zeroCap_isAffineOptimal :
    IsAffineOptimal impact charge ![2, 0] 1 schedule := by
  have hc : ∀ k, 0 ≤ (![2, 0] : Fin 2 → ℝ) k := by intro k; fin_cases k <;> norm_num
  have h : clippedAffine impact charge ![2, 0] 2 = schedule := by
    funext k; fin_cases k <;> norm_num [clippedAffine_apply, impact, charge, schedule]
  rw [← h]
  exact isAffineOptimal_clippedAffine impact_pos hc (h ▸ sum_schedule)

/-- With no periods, exactly one schedule is optimal for the empty order. -/
theorem empty_existsUnique (η b c : Fin 0 → ℝ) : ∃! v, IsAffineOptimal η b c 0 v :=
  existsUnique_isAffineOptimal (fun k ↦ k.elim0) (fun k ↦ k.elim0) le_rfl (by simp)

end MathEconLib.LiquidationFeesExample
