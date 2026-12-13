/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.WelfareScoring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Information lost through a finite garbling

The original signal has law μ and posteriors p. A known row-stochastic kernel K
forgets some information. We use the unnormalized Bayes equations for the
garbled law ν and posteriors q, so no division or convention at null signals is
needed. We use the score normalization of `WelfareScoring.expectedBrier`.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.WelfareScoring Finset

namespace MathEconLib.Examples.BrierGarbling

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]

/-- Expected score of a truthful signal-dependent forecast, optimal by strict propriety. -/
noncomputable def value (μ : FinDist I) (p : I → FinDist A) : ℝ :=
  ∑ i, μ.pmf i * expectedBrier (p i) (p i)

/-- Expected reward of no reporting strategy exceeds the truthful value. -/
theorem optimal (μ : FinDist I) (p r : I → FinDist A) :
    ∑ i, μ.pmf i * expectedBrier (p i) (r i) ≤ value μ p :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (expectedBrier_le_self _ _) (μ.nonneg i)

variable (μ : FinDist I) (K : I → FinDist J) (ν : FinDist J)
  (p : I → FinDist A) (q : J → FinDist A)

/-- The signal chain generates the same joint law of the coarse signal and outcome. -/
def Bayes : Prop := ∀ j a,
  ν.pmf j * (q j).pmf a = ∑ i, μ.pmf i * (K i).pmf j * (p i).pmf a

private theorem coarse_reward (h : Bayes μ K ν p q) (j : J) :
    ν.pmf j * expectedBrier (q j) (q j) =
      ∑ i, μ.pmf i * (K i).pmf j * expectedBrier (p i) (q j) := by
  simp only [expectedBrier, mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, h j a, sum_mul]
  exact sum_congr rfl fun i _ ↦ mul_assoc _ _ _

/-- The drop in the optimal reward is the joint mean squared posterior displacement. -/
theorem loss_eq (h : Bayes μ K ν p q) :
    value μ p - value ν q =
      ∑ i, ∑ j, μ.pmf i * (K i).pmf j * ∑ a, ((p i).pmf a - (q j).pmf a) ^ 2 := by
  unfold value
  simp_rw [coarse_reward μ K ν p q h]
  rw [sum_comm (s := (univ : Finset J)), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have ht : μ.pmf i * expectedBrier (p i) (p i) =
      ∑ j, μ.pmf i * (K i).pmf j * expectedBrier (p i) (p i) := by
    rw [← sum_mul, ← mul_sum, (K i).sum_one, mul_one]
  rw [ht, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [expectedBrier_self, expectedBrier_eq]
  ring

/-- Equality tests posterior preservation exactly on the positive-probability edges. -/
theorem value_eq_iff (h : Bayes μ K ν p q) :
    value μ p = value ν q ↔
    ∀ i j, 0 < μ.pmf i * (K i).pmf j → p i = q j := by
  let L := fun i j ↦ ∑ a, ((p i).pmf a - (q j).pmf a) ^ 2
  have hn : ∀ i j, 0 ≤ μ.pmf i * (K i).pmf j * L i j := fun i j ↦
    mul_nonneg (mul_nonneg (μ.nonneg i) ((K i).nonneg j)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← sub_eq_zero, loss_eq μ K ν p q h]
  constructor
  · intro he i j hw
    have hr := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg (s := univ) (fun j _ ↦ hn i j))).mp he i (mem_univ i)
    have hij := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn i j)).mp hr j (mem_univ j)
    have hz := (mul_eq_zero.mp hij).resolve_left hw.ne'
    apply FinDist.ext
    intro a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ sq_nonneg ((p i).pmf x - (q j).pmf x))).mp hz a (mem_univ a)))
  · intro he
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    rcases (mul_nonneg (μ.nonneg i) ((K i).nonneg j)).eq_or_lt with hz | hw
    · rw [← hz, zero_mul]
    · rw [he i j hw]
      simp

end MathEconLib.Examples.BrierGarbling
