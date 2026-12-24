/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ZeroVariance
public import Mathlib.Tactic.NormNum

/-!
# Tests for zero long-run variance

A fair coin earns its stationary mean but keeps positive long-run variance, so one matching
mean is not enough. A transient training state may repeat with any pay: only cycles through
the stationary support matter. A deterministic flip chain has zero variance for every reward.
-/

open MathEconLib.Probability FinDist

namespace ZeroVarianceTest

@[expose] public noncomputable section

/-- Every period a fair coin decides the next state. -/
def coin : Bool → FinDist Bool := fun _ ↦ FinDist.uniform

/-- Pay one in state `true`. -/
def bit : Bool → ℝ := fun b ↦ if b then 1 else 0

theorem coin_stationary : finMixture FinDist.uniform coin = FinDist.uniform := by
  apply FinDist.ext
  intro j
  rw [finMixture_pmf]
  simp only [coin, uniform_pmf, Fintype.sum_bool, Fintype.card_bool]
  norm_num

theorem coin_poisson : ∀ i, bit i + ((coin i).expect bit - bit i) = 1 / 2 := by
  intro i
  cases i <;> norm_num [coin, bit, expect_eq_sum, uniform_pmf, Fintype.sum_bool]

/-- Falsifier: the coin chain solves the Poisson equation with gain `1/2`, yet its long-run
variance is positive, because the self-loop at `true` carries circulation `1/2`. -/
theorem coin_longRunVariance_pos : 0 < longRunVariance FinDist.uniform coin bit :=
  longRunVariance_pos_of_walk coin_stationary coin_poisson (i := true)
    (by norm_num [uniform_pmf])
    (SupportWalk.tail SupportWalk.refl (by norm_num [coin, uniform_pmf])) (by norm_num [bit])

/-- The coin's long-run variance is the Bernoulli variance `1/4`. -/
theorem coin_longRunVariance : longRunVariance FinDist.uniform coin bit = 1 / 4 := by
  rw [longRunVariance_eq_sum]
  norm_num [coin, bit, uniform_pmf, Fintype.sum_bool]

/-- Training (`true`) repeats with probability `1/2`; the permanent job (`false`) absorbs. -/
def train : Bool → FinDist Bool :=
  fun b ↦ if b then FinDist.uniform else FinDist.pure false

/-- A Poisson potential for the training bonus with gain `0`. -/
def pot : Bool → ℝ := fun b ↦ if b then 2 else 0

theorem train_stationary : finMixture (FinDist.pure false) train = FinDist.pure false := by
  rw [finMixture_pure_left]
  simp [train]

theorem train_poisson : ∀ i, bit i + ((train i).expect pot - pot i) = 0 := by
  intro i
  cases i <;> norm_num [train, bit, pot, expect_eq_sum, uniform_pmf, pure_pmf, Fintype.sum_bool]

/-- Falsifier for a global cycle condition: the long-run variance is zero, while the transient
self-loop at `true` has circulation one. Only cycles through the stationary support count. -/
theorem train_falsifier :
    longRunVariance (FinDist.pure false) train pot = 0 ∧
      SupportWalk train (fun i ↦ bit i - 0) true true (0 + (bit true - 0)) ∧
      0 + (bit true - 0) ≠ 0 := by
  refine ⟨?_, SupportWalk.tail SupportWalk.refl (by norm_num [train, uniform_pmf]),
    by norm_num [bit]⟩
  rw [longRunVariance_eq_sum]
  norm_num [train, pot, pure_pmf, Fintype.sum_bool]

/-- The same zero variance through the cycle criterion. -/
theorem train_zeroCirculation : ZeroCirculation (FinDist.pure false) train fun i ↦ bit i - 0 :=
  (longRunVariance_eq_zero_iff_zeroCirculation train_stationary train_poisson).mp
    train_falsifier.1

/-- A deterministic flip chain has zero long-run variance for every potential: periodicity alone
creates no variance. -/
theorem flip_longRunVariance (μ : FinDist Bool) (v : Bool → ℝ) :
    longRunVariance μ (fun i ↦ FinDist.pure (!i)) v = 0 := by
  have hz : stepVariance (fun i ↦ FinDist.pure (!i)) v = fun _ ↦ (0 : ℝ) :=
    funext fun i ↦ by simp [stepVariance, expect_pure]
  rw [longRunVariance, hz, expect_const]

end

end ZeroVarianceTest

#print axioms FinDist.longRunVariance_eq_sum
#print axioms FinDist.longRunVariance_eq_zero_iff_coboundary
#print axioms FinDist.zeroCirculation_of_longRunVariance_eq_zero
#print axioms FinDist.longRunVariance_eq_zero_of_zeroCirculation
#print axioms FinDist.longRunVariance_eq_zero_iff_zeroCirculation
#print axioms FinDist.longRunVariance_pos_of_walk
#print axioms ZeroVarianceTest.coin_longRunVariance_pos
#print axioms ZeroVarianceTest.coin_longRunVariance
#print axioms ZeroVarianceTest.train_falsifier
#print axioms ZeroVarianceTest.flip_longRunVariance
