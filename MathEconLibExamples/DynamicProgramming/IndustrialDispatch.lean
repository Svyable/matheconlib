/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.VanishingDiscount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Long-lived industrial dispatch

A plant is online or tripped. Dispatching an online plant pays `3` and leaves it
online with probability `1/4`. Maintaining it pays `2` and leaves it online with
probability `3/4`. A tripped plant pays `1` if maintained and `0` if dispatched;
maintenance returns it online with probability `3/4`, while dispatch returns it
with probability `1/4`.

The average-reward rule dispatch-when-online and maintain-when-tripped has gain
`2`, bias `4/3` and `0`, and a rival gap of at least `1/3`. The certified
discount threshold is `2/3`, so that rule is discounted-optimal on `[2/3, 1)`.
The same rule is already optimal at discount `0`, so the threshold is a
sufficient certificate rather than the exact Blackwell switch.

Value convergence `(1 - β) V_β → 2` needs only the additive solution. Policy
stability on `[2/3, 1)` is the interval statement. Exact Blackwell optimality
is the existence of some neighbourhood of discount one on which the rule is
optimal; the positive margin supplies one such neighbourhood, and the computed
threshold need not be the first discount at which the rule becomes optimal.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman.IndustrialDispatch

/-- Bernoulli law on the online/tripped states. `true` is online. -/
def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist Bool :=
  ⟨fun x => if x then p else 1 - p,
    ⟨fun x => by
        cases x
        · exact sub_nonneg.mpr h1
        · exact h0,
      by simp⟩⟩

theorem coin_pmf (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Bool) :
    (coin p h0 h1).pmf x = if x then p else 1 - p :=
  rfl

theorem tv_coin (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    tv (coin p hp0 hp1) (coin q hq0 hq1) = |p - q| := by
  simp only [tv, Fintype.sum_bool, FinDist.pmf, coin, ite_true, Bool.false_eq_true, ite_false]
  rw [show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]
  ring

/-- Online probability after one period. -/
def stay (_online dispatch : Bool) : ℝ :=
  if dispatch then 1 / 4 else 3 / 4

theorem stay_nonneg (online dispatch : Bool) : 0 ≤ stay online dispatch := by
  cases dispatch <;> norm_num [stay]

theorem stay_le_one (online dispatch : Bool) : stay online dispatch ≤ 1 := by
  cases dispatch <;> norm_num [stay]

/-- Dispatch and maintenance on a two-state plant. -/
def plant : Model Bool Bool where
  menu := fun _ => Finset.univ
  available := fun _ => Finset.univ_nonempty
  reward := fun online dispatch =>
    if online then (if dispatch then 3 else 2) else (if dispatch then 0 else 1)
  row := fun online dispatch => coin (stay online dispatch) (stay_nonneg _ _) (stay_le_one _ _)

/-- Dispatch while online, maintain once tripped. -/
def rule : Bool → Bool := fun online => online

/-- Average-reward bias, normalized to zero on the tripped state. -/
def bias : Bool → ℝ := fun online => if online then 4 / 3 else 0

theorem plant_mixes : RowBound plant (1 / 2) := by
  intro i j hij a _ b _
  cases i <;> cases j <;> first
    | exact (hij rfl).elim
    | cases a <;> cases b <;>
        simp [plant, stay, tv_coin] <;> norm_num

theorem plant_score (β : ℝ≥0) (v : Bool → ℝ) (online dispatch : Bool) :
    score plant β v online dispatch =
      plant.reward online dispatch +
        (β : ℝ) * (stay online dispatch * v true + (1 - stay online dispatch) * v false) := by
  simp only [score, plant, FinDist.expect_eq_sum, Fintype.sum_bool, coin_pmf]
  cases online <;> cases dispatch <;> simp [stay]

theorem bias_bounds (i : Bool) : 0 ≤ bias i ∧ bias i ≤ 4 / 3 := by
  cases i <;> norm_num [bias]

theorem bias_span (i j : Bool) : bias i - bias j ≤ 4 / 3 := by
  cases i <;> cases j <;> norm_num [bias]

/-- The dispatch rule solves the average-reward equation with gain `2`. -/
theorem plant_solution (i : Bool) : bellman plant 1 bias i = bias i + 2 := by
  obtain ⟨a, _, ha⟩ := attained plant 1 bias i
  have hrule := score_le_bellman plant 1 bias i (a := rule i) (Finset.mem_univ _)
  rw [ha, plant_score, plant_score] at hrule
  rw [ha, plant_score]
  cases i <;> cases a <;> norm_num [bias, rule, plant, stay] at hrule
  all_goals norm_num [bias, rule, plant, stay]

theorem rule_score (i : Bool) :
    score plant 1 bias i (rule i) = bias i + 2 := by
  rw [plant_score]
  cases i <;> norm_num [bias, rule, plant, stay]

/-- Rival actions trail the dispatch rule by at least `1/3` at unit discount. -/
theorem rival_gap (i b : Bool) (hb : b ≠ rule i) :
    (1 / 3 : ℝ) ≤ gap plant 1 bias i (rule i) b := by
  unfold gap
  rw [rule_score, plant_score]
  cases i <;> cases b <;> simp [rule] at hb <;>
    norm_num [bias, plant, stay]

theorem rival_tv (i b : Bool) :
    tv (plant.row i (rule i)) (plant.row i b) ≤ 1 / 2 := by
  cases i <;> cases b <;> simp [plant, rule, stay, tv_coin] <;> norm_num

/-- The explicit threshold for margin `1/3`, span `4/3` and row distance `1/2`. -/
theorem dispatch_threshold :
    stabilityThreshold (1 / 2) (4 / 3) (1 / 2) (1 / 3) = 2 / 3 := by
  unfold stabilityThreshold
  norm_num

theorem threshold_le_of_tv {τ β : ℝ} (hτ : τ ≤ 1 / 2) (hβ : 2 / 3 ≤ β) :
    stabilityThreshold τ (4 / 3) (1 / 2) (1 / 3) ≤ β := by
  unfold stabilityThreshold
  split_ifs with hle
  · linarith
  · have hden : 0 < τ * (4 / 3) - (1 / 3) * (1 / 2) := by
      have : ¬ τ * (4 / 3) ≤ 1 / 3 := hle
      linarith
    have hcross :
        (τ * (4 / 3) - 1 / 3) / (τ * (4 / 3) - (1 / 3) * (1 / 2)) ≤ 2 / 3 := by
      rw [div_le_iff₀ hden]
      nlinarith only [hτ]
    linarith

/-- Normalized discounted plant values converge to the gain `2`. -/
theorem plant_gain_tendsto (s : Bool) :
    Filter.Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then (1 - (β : ℝ)) * valueFunction plant β hβ s else 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 2) :=
  discounted_gain_tendsto plant bias 2 (4 / 3) plant_solution bias_span s

/-- The dispatch rule is discounted-optimal at every discount in `[2/3, 1)`. -/
theorem rule_safe_on_interval (β : ℝ≥0) (hβ : β < 1) (hlo : 2 / 3 ≤ (β : ℝ))
    (s : Bool) :
    policyStep plant β rule (valueFunction plant β hβ) s =
      valueFunction plant β hβ s := by
  refine policy_stable_on_interval plant (k := 1 / 2) (by norm_num) (by norm_num)
    plant_mixes β hβ bias 2 (4 / 3) (1 / 3) plant_solution bias_span
    (by norm_num) (by norm_num) rule (fun _ => Finset.mem_univ _) ?_ ?_ s
  · intro i b _ hne
    exact rival_gap i b hne
  · intro i b _ _
    exact threshold_le_of_tv (rival_tv i b) hlo

/-- At discount zero the same rule is already optimal, so `2/3` is sufficient
rather than the first discount at which the rule becomes optimal. -/
theorem rule_optimal_at_zero (s : Bool) :
    policyStep plant 0 rule (valueFunction plant 0 (by norm_num)) s =
      valueFunction plant 0 (by norm_num) s := by
  have hfix := congrFun (fixed plant 0 (by norm_num)) s
  have hscore : ∀ b, score plant 0 (valueFunction plant 0 (by norm_num)) s b =
      plant.reward s b := by
    intro b
    simp [score]
  have hbest :
      plant.reward s (rule s) =
        bellman plant 0 (valueFunction plant 0 (by norm_num)) s := by
    obtain ⟨a, _, ha⟩ := attained plant 0 (valueFunction plant 0 (by norm_num)) s
    have hle := score_le_bellman plant 0 (valueFunction plant 0 (by norm_num)) s
      (a := rule s) (Finset.mem_univ _)
    rw [ha, hscore, hscore] at hle
    have heq : plant.reward s (rule s) = plant.reward s a := by
      cases s <;> cases a <;> norm_num [rule, plant] at hle
      all_goals norm_num [rule, plant]
    calc
      plant.reward s (rule s) = plant.reward s a := heq
      _ = score plant 0 (valueFunction plant 0 (by norm_num)) s a := (hscore a).symm
      _ = bellman plant 0 (valueFunction plant 0 (by norm_num)) s := ha.symm
  unfold policyStep
  rw [hscore, hbest, hfix]

/-- A positive average-reward margin supplies some neighbourhood of discount one
on which the rule is optimal. That existence statement is Blackwell optimality;
the explicit threshold is one certificate of it. -/
theorem rule_blackwell_neighbourhood :
    ∃ β0 : ℝ, β0 < 1 ∧ ∀ β : ℝ≥0, β0 ≤ (β : ℝ) → ∀ hβ : β < 1, ∀ s,
      policyStep plant β rule (valueFunction plant β hβ) s =
        valueFunction plant β hβ s :=
  ⟨2 / 3, by norm_num, fun β hlo hβ s => rule_safe_on_interval β hβ hlo s⟩

end MathEconLib.DynamicProgramming.StochasticBellman.IndustrialDispatch
