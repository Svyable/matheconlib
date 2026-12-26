/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.BinaryLoss
public import MathEconLib.Decision.CommonAction

/-!
# Finite tests for preservation of decision value

Fix the prior and fine experiment. Offer a choice between a claim paying one in a
single state and cash equal to the midpoint of two fine posterior probabilities.
These tests, indexed by a state and a pair of reports, work for every garbling of
this experiment. Their prices do not depend on the garbling or the target utility.

This is a fixed-prior criterion under a known garbling. It makes no inference
about states excluded by the prior.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

private noncomputable def mass (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) : ℝ :=
  ∑ t, π.pmf t * (P t).pmf y

private noncomputable def post (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) (t : Θ) : ℝ :=
  π.pmf t * (P t).pmf y / mass π P y

/-- Choose the state claim (true) or the midpoint cash payment (false).
A null report contributes zero to the midpoint by Lean’s
division convention. Only pairs of positive-mass reports are needed for separation. -/
noncomputable def midpointTest [DecidableEq Θ] (π : FinDist Θ) (P : Θ → FinDist Y)
    (t : Θ) (x y : Y) (a : Bool) (s : Θ) : ℝ :=
  if a then (if s = t then 1 else 0) else
    (π.pmf t * (P t).pmf x / (∑ i, π.pmf i * (P i).pmf x) +
      π.pmf t * (P t).pmf y / (∑ i, π.pmf i * (P i).pmf y)) / 2

private theorem post_le [DecidableEq Θ] (π : FinDist Θ) (P : Θ → FinDist Y)
    (M : Y → FinDist Z) (t : Θ) (x y : Y) (z : Z)
    (hx : 0 < mass π P x) (hy : 0 < mass π P y)
    (hxz : 0 < (M x).pmf z) (hyz : 0 < (M y).pmf z)
    (h : decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y) =
      decisionValue π P (midpointTest π P t x y)) :
    post π P x t ≤ post π P y t := by
  by_contra! hlt
  apply h.not_lt
  rw [decisionValue_garble_lt_iff]
  refine ⟨z, ⟨x, hxz, ?_⟩, ⟨y, hyz, ?_⟩⟩
  · have hh : (post π P x t + post π P y t) / 2 < post π P x t := by
      rw [add_comm]
      exact add_div_two_lt_right.mpr hlt
    simp only [signalPayoff, midpointTest, Bool.false_eq_true, ↓reduceIte, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul]
    rw [mul_comm]
    exact (lt_div_iff₀ hx).mp hh
  · have hh : post π P y t < (post π P x t + post π P y t) / 2 := by
      rw [add_comm]
      exact left_lt_add_div_two.mpr hlt
    simp only [signalPayoff, midpointTest, Bool.false_eq_true, ↓reduceIte, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul]
    rw [mul_comm _ ((_ + _) / 2)]
    exact (div_lt_iff₀ hy).mp hh

private theorem normalized_payoff {A : Type*} (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (x y : Y) (h : ∀ t, post π P x t = post π P y t) (a : A) :
    signalPayoff π P u x a / mass π P x = signalPayoff π P u y a / mass π P y := by
  simp only [signalPayoff, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_right_comm, mul_right_comm _ (u a t) (mass π P y)⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact congrArg (· * u a t) (h t)

/-- A finite battery of binary tests suffices for all finite nonempty action menus.
Neither the prior nor any reporting row needs full support. -/
theorem decisionValue_garble_eq_of_midpointTests [DecidableEq Θ]
    (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (h : ∀ t x y, decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y) =
      decisionValue π P (midpointTest π P t x y))
    {A : Type*} [Fintype A] [Nonempty A] (u : A → Θ → ℝ) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u = decisionValue π P u := by
  classical
  rw [decisionValue_garble_eq_iff]
  intro z
  have null (y : Y) (hy : ¬ 0 < mass π P y) (a : A) : signalPayoff π P u y a = 0 :=
    signalPayoff_eq_zero_of_sum_eq_zero π P u y a (le_antisymm (not_lt.mp hy)
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (π.nonneg t) ((P t).nonneg y)))
  by_cases hz : ∃ x, 0 < (M x).pmf z ∧ 0 < mass π P x
  · obtain ⟨x, hxz, hx⟩ := hz
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (signalPayoff π P u x)
    refine ⟨a, ?_⟩
    intro y hyz b
    by_cases hy : 0 < mass π P y
    · have he (t : Θ) := le_antisymm (post_le π P M t x y z hx hy hxz hyz (h t x y))
        (post_le π P M t y x z hy hx hyz hxz (h t y x))
      apply (div_le_div_iff_of_pos_right hy).mp
      rw [← normalized_payoff π P u x y he b, ← normalized_payoff π P u x y he a]
      apply div_le_div_of_nonneg_right _ hx.le
      rw [← ha]
      exact Finset.le_sup' _ (Finset.mem_univ b)
    · rw [null y hy b, null y hy a]
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨a, ?_⟩
    intro y hyz b
    have hy : ¬ 0 < mass π P y := fun hpos ↦ hz ⟨y, hyz, hpos⟩
    rw [null y hy b, null y hy a]

/-- Any strict loss, even for a large menu, has a binary witness drawn from the
same fixed list of tests. The witness certifies strictness, not the loss magnitude. -/
theorem exists_midpointTest_of_decisionValue_garble_lt [DecidableEq Θ]
    (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    {A : Type*} [Fintype A] [Nonempty A] (u : A → Θ → ℝ)
    (h : decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u < decisionValue π P u) :
    ∃ t x y, decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y) <
      decisionValue π P (midpointTest π P t x y) := by
  by_contra! hn
  exact h.ne (decisionValue_garble_eq_of_midpointTests π P M
    (fun t x y ↦ le_antisymm (decisionValue_garble_le π P _ M) (hn t x y)) u)

end MathEconLib.Decision
