/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ReservationFee
public import MathEconLibExamples.DynamicProgramming.CapacityValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Timing the investment in reservoir capacity

The exit reward is the optimized value of the upgraded dam. Until installation
the only available release is normal. Waiting remains possible indefinitely.
For fees between zero and the full-state cutoff, the premium from being able
to delay while dry is two thirds of the installation fee.
The benchmark for that premium is immediate installation. Above the cutoff
the investor may prefer to forgo the project entirely.
-/

@[expose] public noncomputable section

open MathEconLib.DynamicProgramming MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.Examples.DynamicProgramming.CapacityValue MathEconLib.Probability

namespace MathEconLib.Examples.DynamicProgramming.ReservoirTiming

/-- Installation pays the expanded operating value and ends the stopping problem. -/
def linked (t : ℝ) : OptimalStopping.Model Bool where
  exit := valueFunction (dam t true) discount discount_lt
  flow s := (dam t false).reward s false
  row s := (dam t false).row s false

private def tab (x : ℝ) (s : Bool) := if s then x else x / 3

private theorem original (t : ℝ) : valueFunction (dam t false) discount discount_lt = tab 6 := by
  symm
  apply (contracts _ _ discount_lt).fixedPoint_unique
  funext s
  obtain ⟨a, ha, he⟩ := attained (dam t false) discount (tab 6) s
  simp only [dam, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at ha
  rw [he, ha]
  cases s <;> norm_num [dam, score, tab, show (discount : ℝ) = 1 / 2 from rfl,
    FinDist.expect_pure, Harvest.coin, Harvest.half, FinDist.expect_eq_sum, FinDist.pmf,
    FinDist.pure]

private theorem expanded (t : ℝ) (s : Bool) :
    (linked t).exit s = tab (6 + 3 / 2 * max (t - 1) 0) s := by
  let v := valueFunction (dam t true) discount discount_lt s
  let w := valueFunction (dam t false) discount discount_lt s
  let c := (if s then (3 : ℝ) / 2 else 1 / 2) * max (t - 1) 0
  have h : v - w = c := by
    apply le_antisymm
    · exact (investment_iff t (v - w) s).mp (show w ≤ v - (v - w) by linarith)
    · have h : w ≤ v - c := (investment_iff t c s).mpr le_rfl
      linarith
  dsimp only [v, w, c] at h
  rw [original] at h
  change valueFunction (dam t true) discount discount_lt s = _
  cases s <;> norm_num [tab] at * <;> linarith

private theorem waiting (t x : ℝ) (i : Bool) :
    OptimalStopping.waitValue (linked t) discount (tab x) i =
    if i then 3 + x / 2 else x / 3 := by
  cases i <;> norm_num [OptimalStopping.waitValue, linked, dam, tab,
    show (discount : ℝ) = 1 / 2 from rfl, FinDist.expect_pure, Harvest.coin, Harvest.half,
    FinDist.expect_eq_sum, FinDist.pmf,
    FinDist.pure] <;> ring

/-- The dry-state cutoff vanishes at every flow premium. -/
theorem cutoff_linked (t : ℝ) (s : Bool) :
    OptimalStopping.reservationFee (linked t) discount discount_lt s =
      if s then 3 / 2 * max (t - 1) 0 else 0 := by
  have ht := le_max_right (t - 1) (0 : ℝ)
  cases s
  · apply OptimalStopping.reservationFee_eq_of_fixed _ _ _ _ (tab (6 + 3 / 2 * max (t - 1) 0))
    · funext i
      change max ((linked t).exit i - 0) (OptimalStopping.waitValue (linked t) discount _ i) = _
      rw [expanded t, waiting, sub_zero, max_eq_left_iff]
      cases i <;> norm_num [tab]
      linarith
    · rw [expanded t, waiting]
      simp [tab]
  · apply OptimalStopping.reservationFee_eq_of_fixed _ _ _ _ (tab 6)
    · funext i
      change max ((linked t).exit i - 3 / 2 * max (t - 1) 0)
        (OptimalStopping.waitValue (linked t) discount _ i) = _
      rw [expanded t, waiting]
      cases i
      · rw [max_eq_right]
        · norm_num [tab]
        · simp only [tab, Bool.false_eq_true, ↓reduceIte]
          linarith
      · rw [max_eq_left] <;> simp only [tab, ↓reduceIte] <;> linarith
    · rw [expanded t, waiting]
      norm_num [tab]

/-- Full-state willingness to pay also characterizes when it is optimal to
install only at refill. A zero price allows indifference in the dry state. -/
theorem install_iff (t p : ℝ) :
    OptimalStopping.IsOptimal (OptimalStopping.withFee (linked t) p) discount discount_lt id ↔
      p ∈ Set.Icc (0 : ℝ) (3 / 2 * max (t - 1) 0) := by
  rw [OptimalStopping.isOptimal_withFee_iff]
  simp only [Bool.forall_bool, cutoff_linked, Set.mem_Icc, id_eq, Bool.false_eq_true, ↓reduceIte]

/-- If the fee is in the investment region, the option to wait adds two thirds
of the fee while dry, measured against installing immediately. -/
theorem dry_premium (t p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 3 / 2 * max (t - 1) 0) :
    OptimalStopping.valueFunction (OptimalStopping.withFee (linked t) p) discount
      discount_lt false - ((linked t).exit false - p) = 2 / 3 * p := by
  have hv : tab (6 + 3 / 2 * max (t - 1) 0 - p) =
      OptimalStopping.valueFunction (OptimalStopping.withFee (linked t) p) discount
        discount_lt := by
    apply (OptimalStopping.contracts _ _ discount_lt).fixedPoint_unique
    funext i
    change max ((linked t).exit i - p) (OptimalStopping.waitValue (linked t) discount _ i) = _
    rw [expanded, waiting]
    cases i
    · rw [max_eq_right]
      · rfl
      · simp only [tab, Bool.false_eq_true, ↓reduceIte]
        linarith
    · rw [max_eq_left]
      · rfl
      · simp only [tab, ↓reduceIte]
        linarith
  rw [← hv, expanded]
  simp only [tab, Bool.false_eq_true, ↓reduceIte]
  ring

end MathEconLib.Examples.DynamicProgramming.ReservoirTiming
