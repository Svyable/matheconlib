/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.FiniteTests
import Mathlib.Tactic.Linarith

/-!
# Bounding decision losses by midpoint tests

For each output, follow the action optimal at the fine report with the largest
joint mass at that output. A competing report has smaller mass. Its regret is
bounded by the weighted distance between the two posterior vectors, paid for by
the two orders of that report pair in the battery.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

noncomputable section

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

private def prob (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) : ℝ :=
  ∑ t, π.pmf t * (P t).pmf y

private def posterior (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) (t : Θ) : ℝ :=
  π.pmf t * (P t).pmf y / prob π P y

private theorem prob_nn (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) :
    0 ≤ prob π P y :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (π.nonneg t) ((P t).nonneg y)

private theorem joint (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) (t : Θ) :
    π.pmf t * (P t).pmf y = prob π P y * posterior π P y t := by
  unfold posterior
  rcases (prob_nn π P y).eq_or_lt with h | h
  · have he := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (π.nonneg s) ((P s).nonneg y)).mp h.symm t (Finset.mem_univ t)
    rw [← h, zero_mul, he]
  · rw [mul_div_cancel₀ _ h.ne']

private def cell (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (u : Bool → Θ → ℝ) (z : Z) : ℝ :=
  min (∑ y, (M y).pmf z * max (signalPayoff π P u y true - signalPayoff π P u y false) 0)
    (∑ y, (M y).pmf z * max (signalPayoff π P u y false - signalPayoff π P u y true) 0)

private theorem cell_nn (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (u : Bool → Θ → ℝ) (z : Z) : 0 ≤ cell π P M u z := by
  apply le_min <;> exact Finset.sum_nonneg fun y _ ↦
    mul_nonneg ((M y).nonneg z) (le_max_right _ _)

variable [DecidableEq Θ]

private theorem claim_gap (π : FinDist Θ) (P : Θ → FinDist Y) (t : Θ) (x y i : Y) :
    signalPayoff π P (midpointTest π P t x y) i true -
      signalPayoff π P (midpointTest π P t x y) i false =
    prob π P i * (posterior π P i t - (posterior π P x t + posterior π P y t) / 2) := by
  simp only [signalPayoff, midpointTest, Bool.false_eq_true, ↓reduceIte, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul]
  rw [joint π P i t, mul_sub]
  rfl

private theorem directed (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (z : Z) (t : Θ) (x y : Y) (w : ℝ)
    (hx : w ≤ (M x).pmf z * prob π P x) (hy : w ≤ (M y).pmf z * prob π P y)
    (hp : posterior π P y t ≤ posterior π P x t) :
    w * (posterior π P x t - posterior π P y t) / 2 ≤
      cell π P M (midpointTest π P t x y) z := by
  have step (a b : Bool) (i : Y) :
      (M i).pmf z * (signalPayoff π P (midpointTest π P t x y) i a -
        signalPayoff π P (midpointTest π P t x y) i b) ≤
      ∑ j, (M j).pmf z * max (signalPayoff π P (midpointTest π P t x y) j a -
        signalPayoff π P (midpointTest π P t x y) j b) 0 := by
    refine (mul_le_mul_of_nonneg_left (le_max_left _ 0) ((M i).nonneg z)).trans ?_
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    exact mul_nonneg ((M j).nonneg z) (le_max_right _ _)
  apply le_min
  · refine le_trans ?_ (step true false x)
    rw [claim_gap]
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hp)]
  · refine le_trans ?_ (step false true y)
    rw [← neg_sub (signalPayoff _ _ _ y true), claim_gap]
    linarith only [mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hp)]

private theorem distance (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (z : Z) (t : Θ) (x y : Y)
    (h : (M y).pmf z * prob π P y ≤ (M x).pmf z * prob π P x) :
    (M y).pmf z * prob π P y * |posterior π P y t - posterior π P x t| ≤
      cell π P M (midpointTest π P t x y) z + cell π P M (midpointTest π P t y x) z := by
  have e : midpointTest π P t x y = midpointTest π P t y x := by
    funext a s
    unfold midpointTest
    rw [add_comm]
  rcases le_total (posterior π P y t) (posterior π P x t) with hp | hp
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp), ← e]
    linarith only [directed π P M z t x y _ h le_rfl hp]
  · rw [abs_of_nonneg (sub_nonneg.mpr hp), e]
    linarith only [directed π P M z t y x _ le_rfl h hp]

omit [DecidableEq Θ] in
private theorem gap (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) (a b : A) (y : Y) :
    signalPayoff π P u y b - signalPayoff π P u y a =
      prob π P y * ∑ t, posterior π P y t * (u b t - u a t) := by
  rw [signalPayoff, signalPayoff, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_sub, joint π P y t, mul_assoc]

private theorem regret (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (u : A → Θ → ℝ) (hu : ∀ a b t, |u b t - u a t| ≤ 1) (a b : A) (z : Z) (x y : Y)
    (h : (M y).pmf z * prob π P y ≤ (M x).pmf z * prob π P x)
    (ha : signalPayoff π P u x b ≤ signalPayoff π P u x a) :
    (M y).pmf z * (signalPayoff π P u y b - signalPayoff π P u y a) ≤
      ∑ t, (cell π P M (midpointTest π P t x y) z + cell π P M (midpointTest π P t y x) z) := by
  rw [gap, ← mul_assoc]
  have hw := mul_nonneg ((M y).nonneg z) (prob_nn π P y)
  rcases hw.eq_or_lt with he | he
  · rw [← he, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (cell_nn ..) (cell_nn ..)
  have hx : 0 < prob π P x := pos_of_mul_pos_right (he.trans_le h) ((M x).nonneg z)
  replace ha := sub_nonpos.mpr ha
  rw [gap] at ha
  have hn := nonpos_of_mul_nonpos_right ha hx
  refine (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hn)) hw).trans ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← sub_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw) (distance π P M z t x y h)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu a b t)

private theorem charge (c : Y → Y → ℝ) (hc : ∀ x y, 0 ≤ c x y) (r : Y → ℝ)
    (x : Y) (hx : r x = 0) (h : ∀ y, r y ≤ c x y + c y x) :
    ∑ y, r y ≤ ∑ i, ∑ j, c i j := by
  classical
  rw [← Finset.sum_erase_add _ r (Finset.mem_univ x), hx, add_zero,
    ← Finset.add_sum_erase _ (fun i ↦ ∑ j, c i j) (Finset.mem_univ x)]
  refine (Finset.sum_le_sum (fun y _ ↦ h y)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_univ_sum_of_nonneg (hc x))
    (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun j _ ↦ hc i j) (Finset.mem_univ x))

variable [Fintype A] [Nonempty A]

/-- For payoffs with statewise action spread at most one, the sum of the binary
losses over states and **ordered** report pairs bounds the loss of any finite menu.
The two orders count twice. No lower bound on report probabilities is needed. -/
theorem decisionValue_loss_le_sum_midpointTests (π : FinDist Θ) (P : Θ → FinDist Y)
    (M : Y → FinDist Z) (u : A → Θ → ℝ) (hu : ∀ a b t, |u b t - u a t| ≤ 1) :
    decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u ≤
      ∑ x, ∑ y, ∑ t, (decisionValue π P (midpointTest π P t x y) -
        decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y)) := by
  classical
  have : Nonempty Y := by
    by_contra! he
    have ht := π.sum_one
    have : Nonempty Θ := by
      by_contra! ht'
      simp at ht
    have h := (P (Classical.arbitrary Θ)).sum_one
    simp at h
  choose x _ hx using fun z ↦ Finset.exists_max_image Finset.univ
    (fun y ↦ (M y).pmf z * prob π P y) Finset.univ_nonempty
  choose a _ ha using fun y ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty (signalPayoff π P u y)
  refine (sub_le_sub_left (rulePayoff_le_decisionValue π _ u (fun z ↦ a (x z))) _).trans ?_
  rw [decisionValue_sub_rulePayoff_garble]
  let c := fun z x y ↦ ∑ t, cell π P M (midpointTest π P t x y) z
  have reindex : (∑ z, ∑ i, ∑ j, c z i j) =
      ∑ i, ∑ j, ∑ t, ∑ z, cell π P M (midpointTest π P t i j) z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [decisionValue_sub_garble_eq_sum_min]
  refine le_trans ?_ reindex.le
  apply Finset.sum_le_sum
  intro z _
  apply charge (c z) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cell_nn ..) _ (x z)
  · simp [ha]
  intro y
  rw [ha y]
  unfold c
  rw [← Finset.sum_add_distrib]
  apply regret π P M u hu _ _ z (x z) y (hx z y (Finset.mem_univ y))
  rw [← ha]
  exact Finset.le_sup' _ (Finset.mem_univ _)

end

end MathEconLib.Decision
