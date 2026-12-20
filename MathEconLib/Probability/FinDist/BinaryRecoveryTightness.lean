/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.BinaryRecovery
import Mathlib.Tactic.Ring

/-!
# When is binary replay sharp?

Joint TV can use both signals to choose a test. A guessing rule sees only the fine signal.
For either test the squared bound loses exactly the variance of the signed posterior change.
-/

@[expose] public section

namespace MathEconLib.Probability.BinaryRecovery

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private theorem residual (w : FinDist (Z × Y)) (p : Y → FinDist Bool)
    (x : Z × Y → ℝ) (m : ℝ) (hm : m = ∑ i, w i * x i)
    (hx : ∀ i, x i ^ 2 = (p i.2 true - coarsePosterior w p i.1) ^ 2) :
    brierRewardDrop w p / 2 - m ^ 2 = ∑ i, w i * (x i - m) ^ 2 := by
  have h (i : Z × Y) : w i * (x i - m) ^ 2 =
      w i * x i ^ 2 - 2 * m * (w i * x i) + m ^ 2 * w i := by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← hm, show (∑ i, w i) = 1 from w.sum_one, brierRewardDrop_eq]
  simp_rw [hx]
  ring

private theorem tight (w : FinDist (Z × Y)) (p : Y → FinDist Bool)
    (x : Z × Y → ℝ) (m : ℝ) (hm : m = ∑ i, w i * x i)
    (hx : ∀ i, x i ^ 2 = (p i.2 true - coarsePosterior w p i.1) ^ 2) :
    brierRewardDrop w p / 2 = m ^ 2 ↔ ∀ i, 0 < w i → x i = m := by
  have hn : ∀ i ∈ Finset.univ, 0 ≤ w i * (x i - m) ^ 2 :=
    fun i _ => mul_nonneg (w.nonneg i) (sq_nonneg _)
  rw [← sub_eq_zero, residual w p x m hm hx, Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'))
  · intro h i _
    rcases (show 0 ≤ w i from w.nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [h i hi, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- The TV shortfall in squared units is the variance of absolute posterior changes. -/
theorem coarsePosteriorTV_slack (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    brierRewardDrop w p / 2 - coarsePosteriorTV w p ^ 2 =
      ∑ i, w i * (|p i.2 true - coarsePosterior w p i.1| - coarsePosteriorTV w p) ^ 2 :=
  residual w p (fun i => |p i.2 true - coarsePosterior w p i.1|) _
    (coarsePosteriorTV_eq w p) (fun _ => sq_abs _)

/-- Joint TV attains the squared bound exactly for constant absolute change on the support. -/
theorem coarsePosteriorTV_tight_iff (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    brierRewardDrop w p / 2 = coarsePosteriorTV w p ^ 2 ↔
      ∀ i : Z × Y, 0 < w i → |p i.2 true - coarsePosterior w p i.1| = coarsePosteriorTV w p :=
  tight w p (fun i => |p i.2 true - coarsePosterior w p i.1|) _
    (coarsePosteriorTV_eq w p) (fun _ => sq_abs _)

/-- Change in probability of a correct guess when replacing replay by the true joint law. -/
noncomputable def guessingGain (w : FinDist (Z × Y)) (p : Y → FinDist Bool) (g : Y → Bool) : ℝ :=
  ∑ i, (bitSignalMass w (fun j => p j.2 true) (g i.2) i -
    bitSignalMass w (fun j => coarsePosterior w p j.1) (g i.2) i)

/-- A fixed guess attains the absolute bound exactly when the change in probability of
its chosen bit is constant on all positive-mass signal pairs, including its sign. -/
theorem guessingGain_tight_iff (w : FinDist (Z × Y)) (p : Y → FinDist Bool) (g : Y → Bool) :
    brierRewardDrop w p / 2 = guessingGain w p g ^ 2 ↔
      ∀ i : Z × Y, 0 < w i →
        (if g i.2 then p i.2 true - coarsePosterior w p i.1
          else coarsePosterior w p i.1 - p i.2 true) = guessingGain w p g := by
  apply tight
  · unfold guessingGain
    apply Finset.sum_congr rfl
    intro i _
    unfold bitSignalMass
    cases g i.2 <;> simp <;> ring
  · intro i
    cases g i.2 <;> simp
    ring

end MathEconLib.Probability.BinaryRecovery
