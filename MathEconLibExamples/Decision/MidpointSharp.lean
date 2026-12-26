/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.QuantitativeTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharpness of the ordered midpoint sum

Two equally likely states. Only the true state sometimes sends a revealing
report, with conditional probability q. Pool both reports and pay one for a
correct guess. The loss is q/2 and the battery costs q/(2-q), so their ratio
approaches one as q decreases to zero.
-/

@[expose] public section

namespace MathEconLib.Decision.MidpointSharp

open MathEconLib.Probability

noncomputable section

private def fair : FinDist Bool :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by norm_num [Fintype.sum_bool]⟩

private def reports (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (s : Bool) : FinDist Bool :=
  ⟨fun y ↦ if s then (if y then q else 1 - q) else (if y then 0 else 1),
    by intro y; cases s <;> cases y <;> simp <;> linarith,
    by cases s <;> simp⟩

private def pool (_ : Bool) : FinDist Unit := FinDist.pure ()

private def guess (a s : Bool) : ℝ := if a = s then 1 else 0

private def loss (P : Bool → FinDist Bool) (u : Bool → Bool → ℝ) : ℝ :=
  decisionValue fair P u - decisionValue fair (fun θ ↦ FinDist.finMixture (P θ) pool) u

private def delta (P : Bool → FinDist Bool) (u : Bool → Bool → ℝ) (y : Bool) : ℝ :=
  signalPayoff fair P u y true - signalPayoff fair P u y false

private theorem formula (P : Bool → FinDist Bool) (u : Bool → Bool → ℝ) :
    loss P u = min (max (delta P u true) 0 + max (delta P u false) 0)
      (max (-delta P u true) 0 + max (-delta P u false) 0) := by
  rw [loss, decisionValue_sub_garble_eq_sum_min]
  simp [pool, delta, neg_sub, FinDist.pure]

variable (q : ℝ) (hq : 0 < q) (h₁ : q < 1)

private theorem guess_loss : loss (reports q hq h₁) guess = q / 2 := by
  have e (y : Bool) : delta (reports q hq h₁) guess y = if y then q / 2 else -(q / 2) := by
    cases y <;>
      simp [delta, signalPayoff, fair, guess, reports, FinDist.pmf, -FinDist.pmf_eq_coe] <;> ring
  have hp : 0 ≤ q / 2 := by linarith
  rw [formula, e, e]
  simp [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]

private theorem self_loss (x t : Bool) :
    loss (reports q hq h₁) (midpointTest fair (reports q hq h₁) t x x) = 0 := by
  have hd : 0 < 1 / 2 * (1 - q) + 1 / 2 := by linarith
  have e : delta (reports q hq h₁) (midpointTest fair (reports q hq h₁) t x x) x = 0 := by
    cases x <;> cases t <;>
      simp [delta, signalPayoff, midpointTest, fair, reports, FinDist.pmf, -FinDist.pmf_eq_coe] <;>
      field_simp <;> ring
  rw [formula]
  cases x <;> rw [e] <;> simp only [neg_zero, max_self, zero_add, add_zero] <;>
    generalize delta _ _ _ = d <;> cases le_total d 0 with
    | inl h => simp [max_eq_right h, neg_nonneg.mpr h]
    | inr h => simp [h]

private theorem cross_loss (t : Bool) :
    loss (reports q hq h₁) (midpointTest fair (reports q hq h₁) t true false) =
      q / (4 * (2 - q)) := by
  have hd : 0 < 1 / 2 * (1 - q) + 1 / 2 := by linarith
  have he : 0 < 2 - q := by linarith
  let v := q / (4 * (2 - q))
  have hv : 0 ≤ v := by unfold v; exact div_nonneg hq.le (by linarith)
  have hb : v ≤ 1 / 4 := by
    unfold v
    rw [div_le_iff₀ (by linarith : 0 < 4 * (2 - q))]
    linarith
  have e (y : Bool) :
      delta (reports q hq h₁) (midpointTest fair (reports q hq h₁) t true false) y =
        if t then (if y then v else -(1 / 4)) else (if y then -v else 1 / 4) := by
    cases y <;> cases t <;>
      simp [delta, signalPayoff, midpointTest, fair, reports, FinDist.pmf,
        -FinDist.pmf_eq_coe, v] <;>
      field_simp <;> ring
  rw [formula, e, e]
  cases t <;> norm_num [max_eq_left hv, max_eq_right (neg_nonpos.mpr hv),
    min_eq_left hb, min_eq_right hb] <;> rfl

private theorem total :
    (∑ x, ∑ y, ∑ t, loss (reports q hq h₁) (midpointTest fair (reports q hq h₁) t x y)) =
      q / (2 - q) := by
  have swap (t : Bool) : midpointTest fair (reports q hq h₁) t false true =
      midpointTest fair (reports q hq h₁) t true false := by
    funext a s
    unfold midpointTest
    rw [add_comm]
  simp only [Fintype.sum_bool, self_loss, swap, cross_loss]
  have hd : 0 < 2 - q := by linarith
  field_simp
  ring

/-- No constant below one works uniformly, even with two states, two reports,
two actions, a uniform prior, complete pooling and payoffs in the unit interval. -/
theorem exists_loss_gt_mul_midpoint_sum (c : ℝ) (hc : c < 1) :
    ∃ (π : FinDist Bool) (P : Bool → FinDist Bool) (M : Bool → FinDist Unit)
      (u : Bool → Bool → ℝ), (∀ s, π.pmf s = 1 / 2) ∧
      (∀ a s, u a s ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ a b t, |u b t - u a t| ≤ 1) ∧
      c * (∑ x, ∑ y, ∑ t, (decisionValue π P (midpointTest π P t x y) -
        decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y))) <
      decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u := by
  let p := min (1 / 2 : ℝ) (1 - c)
  have hp : 0 < p := lt_min (by norm_num) (by linarith)
  have hl : p < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨fair, reports p hp hl, pool, guess, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro a s
    cases a <;> cases s <;> norm_num [guess]
  · intro a b t
    cases a <;> cases b <;> cases t <;> norm_num [guess]
  · change c * (∑ x, ∑ y, ∑ t, loss (reports p hp hl)
      (midpointTest fair (reports p hp hl) t x y)) < loss (reports p hp hl) guess
    rw [total, guess_loss, ← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < 2 - p)]
    have h : p ≤ 1 - c := min_le_right _ _
    linarith only [mul_lt_mul_of_pos_right (show c < (2 - p) / 2 by linarith) hp]

end

end MathEconLib.Decision.MidpointSharp
