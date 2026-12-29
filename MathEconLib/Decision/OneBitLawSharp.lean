/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Decision.OneBitLaw
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-bit law is sharp

`experimentValue_sub_le_oneBit` bounds the gain `D` from a signal about a binary
state by the gain `B` from its best one-bit summary and the belief spread `A`:
`D ≤ 2 * B * (1 + log⁺ (A / B))`.  Here we show that the constant cannot be
improved: for every `r > 1`, the least upper bound of `D / B` over all problems
with payoffs in `[0, 1]` and `A ≤ r * B` is exactly `2 * (1 + log r)`
(`isLUB_oneBit`).

The extremal problems are symmetric staircases.  There is a safe action and, for
each side and each level `i = 0, …, K`, one signal and one bet.  Signals at level
`i` move the belief by `δ ^ i / 2`; their probabilities are chosen so that a bet
collects from its own level and all more extreme ones the same amount at every
level.  All bets are then equally good as a single addition to the safe action,
while together they collect `2 * (1 + K * (1 - 1 / g))` times as much, where `g`
is the ratio of consecutive slopes.  Letting `K` grow with `g ^ K` fixed gives the
logarithm.
-/

@[expose] public section

namespace MathEconLib.Decision

open Finset

namespace Staircase

/-- `1` when the two sides agree, `-1` otherwise. -/
def side (σ τ : Bool) : ℝ := if σ = τ then 1 else -1

/-- The belief shift `δ ^ i / 2` at level `i`. -/
noncomputable def shift (δ : ℝ) (i : ℕ) : ℝ := δ ^ i / 2

/-- Increments of the geometric staircase `1, g, g ^ 2, …`. -/
def step (g : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => g ^ (i + 1) - g ^ i

/-- The weight of one signal at level `i`. -/
noncomputable def weight (δ g b : ℝ) (i : ℕ) : ℝ := b * step g i / shift δ i

/-- Joint weights: signal `(i, σ)` moves the belief by `shift δ i` towards state `σ`; the
signal `none` is uninformative and carries the remaining probability. -/
noncomputable def joint (δ g b : ℝ) (K : ℕ) (ω : Bool) : Option (Fin (K + 1) × Bool) → ℝ
  | none => 1 / 2 - ∑ i : Fin (K + 1), weight δ g b i
  | some (i, σ) => weight δ g b i * (1 / 2 + side σ ω * shift δ i)

/-- Payoffs: the safe action pays `1 / 2`; bet `(i, σ)` on state `σ` has slope
`1 / ((1 + δ) * g ^ i)` in the belief and breaks even at the belief shift `δ * shift δ i`. -/
noncomputable def payoff (δ g : ℝ) (K : ℕ) (ω : Bool) : Option (Fin (K + 1) × Bool) → ℝ
  | none => 1 / 2
  | some (i, σ) => 1 / 2 + (side σ ω / 2 - δ * shift δ i) / ((1 + δ) * g ^ (i : ℕ))

theorem sum_step (g : ℝ) (i : ℕ) : ∑ l ∈ Finset.range (i + 1), step g l = g ^ i := by
  induction i with
  | zero => simp [step]
  | succ i ih => rw [Finset.sum_range_succ, ih, step]; ring

variable {δ g b : ℝ} {K : ℕ}

theorem step_nonneg (hg : 1 ≤ g) (i : ℕ) : 0 ≤ step g i := by
  cases i with
  | zero => exact zero_le_one
  | succ i => exact sub_nonneg.2 (pow_le_pow_right₀ hg (Nat.le_succ i))

theorem shift_pos (hδ : 0 < δ) (i : ℕ) : 0 < shift δ i := by unfold shift; positivity

theorem shift_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i : ℕ) : shift δ i ≤ 1 / 2 := by
  unfold shift
  have := pow_le_one₀ hδ.le hδ1 (n := i)
  linarith

theorem weight_nonneg (hδ : 0 < δ) (hg : 1 ≤ g) (hb : 0 ≤ b) (i : ℕ) : 0 ≤ weight δ g b i :=
  div_nonneg (mul_nonneg hb (step_nonneg hg i)) (shift_pos hδ i).le

theorem weight_mul_shift (hδ : 0 < δ) (i : ℕ) : weight δ g b i * shift δ i = b * step g i :=
  div_mul_cancel₀ _ (shift_pos hδ i).ne'

/-- The total weight is small when `b` is small. -/
theorem sum_weight_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 1 ≤ g) (hb : 0 ≤ b) :
    ∑ i : Fin (K + 1), weight δ g b i ≤ b * g ^ K * (2 / δ ^ K) := by
  calc ∑ i : Fin (K + 1), weight δ g b i ≤ ∑ i : Fin (K + 1), b * step g i * (2 / δ ^ K) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [weight, div_eq_mul_inv]
        have h1 : (shift δ i)⁻¹ ≤ 2 / δ ^ K := by
          rw [shift, inv_div]
          have := pow_le_pow_of_le_one hδ.le hδ1 (Nat.lt_succ_iff.1 i.2)
          gcongr
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hb (step_nonneg hg i))
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (step g), sum_step]

theorem sum_joint (ω : Bool) : ∑ x, joint δ g b K ω x = 1 / 2 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h (i : Fin (K + 1)) : ∑ σ, joint δ g b K ω (some (i, σ)) = weight δ g b i := by
    cases ω <;> simp [joint, side] <;> ring
  simp only [h]
  simp only [joint]
  ring

theorem joint_nonneg (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 1 ≤ g) (hb : 0 ≤ b)
    (hW : ∑ i : Fin (K + 1), weight δ g b i ≤ 1 / 4) (ω : Bool)
    (x : Option (Fin (K + 1) × Bool)) : 0 ≤ joint δ g b K ω x := by
  rcases x with _ | ⟨i, σ⟩
  · simp only [joint]; linarith
  · refine mul_nonneg (weight_nonneg hδ hg hb i) ?_
    have h1 := shift_pos hδ (i : ℕ)
    have h2 := shift_le hδ hδ1 (i : ℕ)
    unfold side
    split_ifs <;> linarith

theorem payoff_mem (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 1 ≤ g) (ω : Bool)
    (a : Option (Fin (K + 1) × Bool)) : payoff δ g K ω a ∈ Set.Icc (0 : ℝ) 1 := by
  rcases a with _ | ⟨i, σ⟩
  · constructor <;> norm_num [payoff]
  · have h1 := shift_pos hδ (i : ℕ)
    have h2 := shift_le hδ hδ1 (i : ℕ)
    have hgi := one_le_pow₀ hg (n := (i : ℕ))
    have hd : 0 < (1 + δ) * g ^ (i : ℕ) := by positivity
    have h3 : 1 + δ ≤ (1 + δ) * g ^ (i : ℕ) := le_mul_of_one_le_right (by positivity) hgi
    have h4 : |(side σ ω / 2 - δ * shift δ i) / ((1 + δ) * g ^ (i : ℕ))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      have h5 : |side σ ω / 2 - δ * shift δ i| ≤ (1 + δ) / 2 := by
        rw [abs_le]
        unfold side
        split_ifs <;> constructor <;> nlinarith
      linarith
    obtain ⟨h5, h6⟩ := abs_le.1 h4
    simp only [payoff, Set.mem_Icc]
    constructor <;> linarith

/-- The even prior on two states. -/
noncomputable def prior : Bool → ℝ := fun _ ↦ 1 / 2

/-- The staircase experiment. -/
noncomputable def experiment (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 1 ≤ g) (hb : 0 ≤ b)
    (hW : ∑ i : Fin (K + 1), weight δ g b i ≤ 1 / 4) :
    FiniteExperiment Bool (Option (Fin (K + 1) × Bool)) where
  kernel ω x := 2 * joint δ g b K ω x
  kernel_nonneg ω x := mul_nonneg two_pos.le (joint_nonneg hδ hδ1 hg hb hW ω x)
  kernel_sum_one ω := by rw [← Finset.mul_sum, sum_joint]; norm_num

section Values

variable (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 1 ≤ g) (hb : 0 ≤ b)
  (hW : ∑ i : Fin (K + 1), weight δ g b i ≤ 1 / 4)

/-- The gain of an action over the safe one at each signal. -/
noncomputable def gain (δ g b : ℝ) (K : ℕ) :
    Option (Fin (K + 1) × Bool) → Option (Fin (K + 1) × Bool) → ℝ
  | _, none => 0
  | none, some (i, _) => -(1 - 2 * ∑ l : Fin (K + 1), weight δ g b l) * (δ * shift δ i) /
      ((1 + δ) * g ^ (i : ℕ))
  | some (l, τ), some (i, σ) => weight δ g b l * (side σ τ * shift δ l - δ * shift δ i) /
      ((1 + δ) * g ^ (i : ℕ))

theorem signalPayoff_eq (x a : Option (Fin (K + 1) × Bool)) :
    signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x a =
      signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x none + gain δ g b K x a := by
  rcases a with _ | ⟨i, σ⟩
  · cases x <;> simp [gain]
  · rcases x with _ | ⟨l, τ⟩
    · simp only [signalPayoff, Fintype.sum_bool, prior, experiment, payoff, joint, gain]
      cases σ <;> simp only [side, reduceCtorEq, ite_true, ite_false] <;> ring
    · simp only [signalPayoff, Fintype.sum_bool, prior, experiment, payoff, joint, gain]
      cases σ <;> cases τ <;> simp only [side, reduceCtorEq, ite_true, ite_false] <;> ring

theorem sum_safe : ∑ x, signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x none =
    1 / 2 := by
  rw [sum_signalPayoff]
  simp [prior, payoff]

include hδ hδ1 hg hb

/-- Each bet collects at most `b / (1 + δ)` from the informative signals. -/
theorem sum_max_gain_le (i : Fin (K + 1)) (σ : Bool) :
    ∑ y : Fin (K + 1) × Bool, max (gain δ g b K (some y) (some (i, σ))) 0 ≤ b / (1 + δ) := by
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  have hd : 0 < (1 + δ) * g ^ (i : ℕ) := by positivity
  have hterm (l : Fin (K + 1)) : ∑ τ, max (gain δ g b K (some (l, τ)) (some (i, σ))) 0 ≤
      if (l : ℕ) ∈ Finset.range ((i : ℕ) + 1) then
        b * step g l / ((1 + δ) * g ^ (i : ℕ)) else 0 := by
    have hw := weight_nonneg hδ hg hb (l : ℕ)
    have hsl := shift_pos hδ (l : ℕ)
    have hsi := shift_pos hδ (i : ℕ)
    have hoff (τ : Bool) (hτ : σ ≠ τ) :
        max (gain δ g b K (some (l, τ)) (some (i, σ))) 0 = 0 := by
      refine max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hw ?_) hd.le)
      rw [side, ite_eq_right hτ]
      nlinarith
    have hon : max (gain δ g b K (some (l, σ)) (some (i, σ))) 0 ≤
        if (l : ℕ) ∈ Finset.range ((i : ℕ) + 1) then
          b * step g l / ((1 + δ) * g ^ (i : ℕ)) else 0 := by
      simp only [gain, side, ite_true, one_mul]
      split_ifs with hli
      · refine max_le ?_ (div_nonneg (mul_nonneg hb (step_nonneg hg _)) hd.le)
        rw [← weight_mul_shift (b := b) (g := g) hδ]
        have : shift δ l - δ * shift δ i ≤ shift δ l := by nlinarith
        gcongr
      · refine max_le (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hw ?_) hd.le) le_rfl
        have hil : (i : ℕ) + 1 ≤ l := by
          rw [Finset.mem_range] at hli
          omega
        have := pow_le_pow_of_le_one hδ.le hδ1 hil
        rw [pow_succ] at this
        unfold shift
        linarith
    rw [Fintype.sum_bool]
    cases σ
    · rw [hoff true (by simp), zero_add]; exact hon
    · rw [hoff false (by simp), add_zero]; exact hon
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l ∈ Finset.range ((i : ℕ) + 1) then
        b * step g l / ((1 + δ) * g ^ (i : ℕ)) else 0), Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (Finset.range_mono (Nat.succ_le_of_lt i.2)),
    ← Finset.sum_div, ← Finset.mul_sum, sum_step]
  exact (mul_div_mul_right _ _ (by positivity)).le

include hW

theorem gain_none_le (hbs : 4 * (b * g ^ K) ≤ δ ^ (K + 1)) (i : Fin (K + 1)) (σ : Bool) :
    gain δ g b K none (some (i, σ)) ≤ -(b / (1 + δ)) := by
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  have hd : 0 < (1 + δ) * g ^ (i : ℕ) := by positivity
  have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.1 i.2
  have h1 : g ^ (i : ℕ) ≤ g ^ K := pow_le_pow_right₀ hg hiK
  have h2 : δ ^ K ≤ δ ^ (i : ℕ) := pow_le_pow_of_le_one hδ.le hδ1 hiK
  have h3 : b * g ^ (i : ℕ) ≤ 1 / 2 * (δ * shift δ i) := by
    have h4 : b * g ^ (i : ℕ) ≤ b * g ^ K := by gcongr
    have h5 : δ ^ (K + 1) ≤ δ * δ ^ (i : ℕ) := by rw [pow_succ']; gcongr
    unfold shift
    linarith
  have hs := mul_pos hδ (shift_pos hδ (i : ℕ))
  rw [gain, neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hd]
  have h6 : 1 / 2 * (δ * shift δ i) ≤
      (1 - 2 * ∑ l : Fin (K + 1), weight δ g b l) * (δ * shift δ i) := by
    gcongr
    linarith
  calc b * ((1 + δ) * g ^ (i : ℕ)) = b * g ^ (i : ℕ) * (1 + δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h3.trans h6) (by positivity)

omit hδ1 hb in
theorem gain_none_nonpos (a : Option (Fin (K + 1) × Bool)) : gain δ g b K none a ≤ 0 := by
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  rcases a with _ | ⟨i, σ⟩
  · exact le_rfl
  · have hs := mul_pos hδ (shift_pos hδ (i : ℕ))
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le) (by positivity)

end Values

section Bounds

variable (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 1 ≤ g) (hb : 0 ≤ b)
  (hW : ∑ i : Fin (K + 1), weight δ g b i ≤ 1 / 4)

theorem messageValue_two_le (hbs : 4 * (b * g ^ K) ≤ δ ^ (K + 1)) :
    messageValue prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) 2 ≤ 1 / 2 + b / (1 + δ) := by
  classical
  refine messageValue_le_of_menu _ _ _ two_pos fun D hD hcard ↦ ?_
  set B := b / (1 + δ) with hB
  have hB0 : 0 ≤ B := by positivity
  let r : ℝ := if none ∈ D then 0 else B
  -- the uninformative signal
  have hcentre : D.sup' hD (gain δ g b K none) ≤ -r := by
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    simp only [r]
    split_ifs with h
    · rw [neg_zero]; exact gain_none_nonpos hδ hg hW a
    · rcases a with _ | ⟨i, σ⟩
      · exact absurd ha h
      · exact gain_none_le hδ hδ1 hg hb hW hbs i σ
  -- the informative signals
  have hrest (y : Fin (K + 1) × Bool) : D.sup' hD (gain δ g b K (some y)) ≤
      ∑ a ∈ D.erase none, max (gain δ g b K (some y) a) 0 := by
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rcases a with _ | a
    · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    · exact (le_max_left _ _).trans (Finset.single_le_sum
        (f := fun a ↦ max (gain δ g b K (some y) a) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_erase.2 ⟨by simp, ha⟩))
  have hsum : ∑ y, D.sup' hD (gain δ g b K (some y)) ≤ (D.erase none).card * B := by
    refine (Finset.sum_le_sum fun y _ ↦ hrest y).trans ?_
    rw [Finset.sum_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a ha ↦ ?_
    rcases a with _ | ⟨i, σ⟩
    · simp at ha
    · exact sum_max_gain_le hδ hδ1 hg hb i σ
  have hcount : ((D.erase none).card : ℝ) * B ≤ B + r := by
    simp only [r]
    split_ifs with h
    · have h1 : (D.erase none).card ≤ 1 := by rw [Finset.card_erase_of_mem h]; omega
      have : ((D.erase none).card : ℝ) ≤ 1 := by exact_mod_cast h1
      nlinarith
    · have h1 : (D.erase none).card ≤ 2 := by rwa [Finset.erase_eq_of_notMem h]
      have : ((D.erase none).card : ℝ) ≤ 2 := by exact_mod_cast h1
      nlinarith
  have hshift (x : Option (Fin (K + 1) × Bool)) :
      D.sup' hD (signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x) ≤
        signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x none +
          D.sup' hD (gain δ g b K x) := by
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rw [signalPayoff_eq]
    exact add_le_add_right (Finset.le_sup' (gain δ g b K x) ha) _
  refine (Finset.sum_le_sum fun x _ ↦ hshift x).trans ?_
  rw [Finset.sum_add_distrib, sum_safe, Fintype.sum_option (fun x ↦ D.sup' hD (gain δ g b K x))]
  linarith

include hδ hg in
theorem priorValue_eq : priorValue prior (payoff δ g K) = 1 / 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
  · have hg0 : 0 < g := zero_lt_one.trans_le hg
    rcases a with _ | ⟨i, σ⟩
    · simp [prior, payoff]
    · have hs := mul_pos hδ (shift_pos hδ (i : ℕ))
      have h : ∑ θ, prior θ * payoff δ g K θ (some (i, σ)) =
          1 / 2 - δ * shift δ i / ((1 + δ) * g ^ (i : ℕ)) := by
        cases σ <;> simp only [Fintype.sum_bool, prior, payoff, side, reduceCtorEq, ite_true,
          ite_false] <;> ring
      rw [h]
      exact sub_le_self _ (by positivity)
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ none))
    simp [prior, payoff]

include hδ hg in
theorem gain_diag (i : Fin (K + 1)) (σ : Bool) :
    gain δ g b K (some (i, σ)) (some (i, σ)) =
      (1 - δ) / (1 + δ) * (b * (step g i / g ^ (i : ℕ))) := by
  have h := weight_mul_shift (b := b) (g := g) hδ i
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  simp only [gain, side, ite_true, one_mul]
  have e : weight δ g b i * (shift δ i - δ * shift δ i) =
      (1 - δ) * (weight δ g b i * shift δ i) := by ring
  rw [e, h]
  field_simp

theorem le_messageValue_two :
    1 / 2 + (1 - δ) / (1 + δ) * b ≤
      messageValue prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) 2 := by
  classical
  have h := sum_max_le_messageValue_two_sub prior (experiment hδ hδ1 hg hb hW) (payoff δ g K)
    (a₀ := none) (by rw [priorValue_eq hδ hg]; simp [prior, payoff]) (some (0, true))
  have h1 := Finset.single_le_sum (f := fun x ↦ max
    (signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x (some (0, true)) -
      signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x none) 0)
    (fun x _ ↦ le_max_right _ _) (Finset.mem_univ (some (0, true)))
  have h2 := ((le_max_left _ _).trans h1).trans h
  rw [signalPayoff_eq, add_sub_cancel_left, gain_diag hδ hg, priorValue_eq hδ hg] at h2
  simp only [Fin.val_zero, step, pow_zero, div_one, mul_one] at h2
  linarith

theorem le_experimentValue :
    1 / 2 + 2 * ((1 - δ) / (1 + δ) * b * (1 + K * (1 - 1 / g))) ≤
      experimentValue prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) := by
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  have hstep : ∑ i : Fin (K + 1), step g i / g ^ (i : ℕ) = 1 + K * (1 - 1 / g) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ step g i / g ^ i), Finset.sum_range_succ']
    have h (i : ℕ) : step g (i + 1) / g ^ (i + 1) = 1 - 1 / g := by
      rw [step]; field_simp; ring
    rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [step, pow_zero, div_one]
    ring
  calc 1 / 2 + 2 * ((1 - δ) / (1 + δ) * b * (1 + K * (1 - 1 / g)))
      = ∑ x, (signalPayoff prior (experiment hδ hδ1 hg hb hW) (payoff δ g K) x none +
          gain δ g b K x x) := by
        rw [Finset.sum_add_distrib, sum_safe, Fintype.sum_option, Fintype.sum_prod_type]
        have h0 : gain δ g b K none none = 0 := rfl
        simp only [gain_diag hδ hg, Fintype.sum_bool, h0]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hstep]
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← signalPayoff_eq]
        exact signalPayoff_le_sup _ _ _ x x

theorem beliefSpread_eq : beliefSpread prior (experiment hδ hδ1 hg hb hW) = b * g ^ K := by
  have h (i : Fin (K + 1)) (σ : Bool) :
      |(experiment hδ hδ1 hg hb hW).kernel true (some (i, σ)) -
        (experiment hδ hδ1 hg hb hW).kernel false (some (i, σ))| = 4 * (b * step g i) := by
    have hnn : 0 ≤ 4 * (b * step g i) := by have := step_nonneg hg (i : ℕ); positivity
    rw [← abs_of_nonneg hnn, ← weight_mul_shift (b := b) (g := g) hδ]
    cases σ
    · rw [← abs_neg]
      congr 1
      simp only [experiment, joint, side, reduceCtorEq, ite_true, ite_false]; ring
    · congr 1
      simp only [experiment, joint, side, reduceCtorEq, ite_true, ite_false]; ring
  have h0 : (experiment hδ hδ1 hg hb hW).kernel true none -
      (experiment hδ hδ1 hg hb hW).kernel false none = 0 := by simp [experiment, joint]
  rw [beliefSpread, Fintype.sum_option, h0, Fintype.sum_prod_type]
  simp only [h, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum, prior, abs_zero]
  rw [Fin.sum_univ_eq_sum_range (step g), sum_step]
  ring

end Bounds

/-- Parameters for which the staircase comes within any margin of the one-bit law. -/
theorem exists_params {r t : ℝ} (hr : 1 < r) (ht : t < 2 * (1 + Real.log r)) :
    ∃ (δ g : ℝ) (K : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ g ∧ g ^ K = r * ((1 - δ) / (1 + δ)) ∧
      t < 2 * ((1 - δ) * (1 + K * (1 - 1 / g))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  -- first choose `δ`
  have hc : Filter.Tendsto (fun δ : ℝ ↦ r * ((1 - δ) / (1 + δ))) (nhds 0) (nhds r) := by
    have : ContinuousAt (fun δ : ℝ ↦ r * ((1 - δ) / (1 + δ))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    simpa [ContinuousAt] using this
  have hf : Filter.Tendsto
      (fun δ : ℝ ↦ 2 * ((1 - δ) * (1 + Real.log (r * ((1 - δ) / (1 + δ)))))) (nhds 0)
      (nhds (2 * (1 + Real.log r))) := by
    have h1 : Filter.Tendsto (fun δ : ℝ ↦ 1 - δ) (nhds 0) (nhds 1) := by
      have : ContinuousAt (fun δ : ℝ ↦ 1 - δ) 0 := by fun_prop
      simpa [ContinuousAt] using this
    simpa using (h1.mul ((hc.log hr0.ne').const_add 1)).const_mul 2
  have hev := (hf.eventually (lt_mem_nhds ht)).and ((hc.eventually (lt_mem_nhds hr)).and
    (gt_mem_nhds zero_lt_one))
  obtain ⟨δ, ⟨h1, h2, h3⟩, hδ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have hδ0 : 0 < δ := hδ
  set L := Real.log (r * ((1 - δ) / (1 + δ))) with hL
  have hL0 : 0 < L := Real.log_pos h2
  -- then choose `K`
  have hK : Filter.Tendsto (fun K : ℕ ↦ 2 * ((1 - δ) * (1 + L / (1 + L / K)))) Filter.atTop
      (nhds (2 * ((1 - δ) * (1 + L)))) := by
    have h4 := (tendsto_const_div_atTop_nhds_zero_nat L).const_add 1
    rw [add_zero] at h4
    have h5 := (tendsto_const_nhds (x := L)).div h4 one_ne_zero
    rw [div_one] at h5
    exact ((h5.const_add 1).const_mul (1 - δ)).const_mul 2
  obtain ⟨K, h4, h5⟩ := ((hK.eventually (lt_mem_nhds h1)).and
    (Filter.eventually_gt_atTop 0)).exists
  have hK0 : (0 : ℝ) < K := by exact_mod_cast h5
  refine ⟨δ, Real.exp (L / K), K, hδ0, h3, Real.one_le_exp (by positivity), ?_, h4.trans_le ?_⟩
  · rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hK0.ne', hL,
      Real.exp_log (zero_lt_one.trans h2)]
  · have h6 : L / (1 + L / K) ≤ K * (1 - 1 / Real.exp (L / K)) := by
      have h7 : 1 / Real.exp (L / K) ≤ 1 / (1 + L / K) := by
        have := Real.add_one_le_exp (L / K)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h8 : L / (1 + L / K) = K * (1 - 1 / (1 + L / K)) := by field_simp; ring
      rw [h8]
      gcongr
    have : 0 ≤ 1 - δ := by linarith
    gcongr

end Staircase

open Staircase in
/-- **The one-bit law is sharp.** Among all decision problems with a binary state, payoffs in
`[0, 1]`, finitely many signals and a bit that is worth `B > 0`, with belief spread at most
`r * B`, the least upper bound of `(value of the signal) / B` is `2 * (1 + log r)`, for every
`r > 1`. -/
theorem isLUB_oneBit {r : ℝ} (hr : 1 < r) :
    IsLUB {t : ℝ | ∃ (X A : Type) (_ : Fintype X) (_ : Fintype A) (_ : Nonempty A)
        (p : Bool → ℝ) (E : FiniteExperiment Bool X) (u : Bool → A → ℝ),
        (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 ∧ (∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1) ∧
        0 < messageValue p E u 2 - priorValue p u ∧
        beliefSpread p E ≤ r * (messageValue p E u 2 - priorValue p u) ∧
        t = (experimentValue p E u - priorValue p u) /
          (messageValue p E u 2 - priorValue p u)}
      (2 * (1 + Real.log r)) := by
  refine ⟨?_, fun c hc ↦ le_of_forall_lt fun t ht ↦ ?_⟩
  · rintro t ⟨X, A, _, _, _, p, E, u, hp, hp1, hu, hB, hA, rfl⟩
    have h := experimentValue_sub_le_oneBit E hp hp1 hu
    rw [div_le_iff₀ hB]
    refine h.trans ?_
    have h1 : beliefSpread p E / (messageValue p E u 2 - priorValue p u) ≤ r :=
      (div_le_iff₀ hB).2 hA
    have h2 : 0 ≤ beliefSpread p E / (messageValue p E u 2 - priorValue p u) :=
      div_nonneg (beliefSpread_nonneg E hp) hB.le
    have h3 := Real.posLog_le_posLog (by linarith) h1
    rw [Real.posLog_eq_log (hr.le.trans (le_abs_self r))] at h3
    calc 2 * (messageValue p E u 2 - priorValue p u) * _
        ≤ 2 * (messageValue p E u 2 - priorValue p u) * (1 + Real.log r) := by gcongr
      _ = _ := by ring
  · obtain ⟨δ, g, K, hδ, hδ1, hg, hgK, hlt⟩ := exists_params hr ht
    have hg0 : 0 < g := zero_lt_one.trans_le hg
    -- a small overall scale
    let b : ℝ := δ ^ (K + 1) / (8 * g ^ K)
    have hb : 0 < b := by positivity
    have hbg : b * g ^ K = δ ^ (K + 1) / 8 := by simp only [b]; field_simp
    have hW : ∑ i : Fin (K + 1), weight δ g b i ≤ 1 / 4 := by
      refine (sum_weight_le hδ hδ1.le hg hb.le).trans ?_
      have e : δ ^ (K + 1) / 8 * (2 / δ ^ K) = δ / 4 := by field_simp; ring
      rw [hbg, e]
      linarith
    have hbs : 4 * (b * g ^ K) ≤ δ ^ (K + 1) := by
      rw [hbg]
      have : 0 < δ ^ (K + 1) := by positivity
      linarith
    have hlow := le_messageValue_two hδ hδ1.le hg hb.le hW
    have hupp := messageValue_two_le hδ hδ1.le hg hb.le hW hbs
    have hfull := le_experimentValue hδ hδ1.le hg hb.le hW
    have hprior := priorValue_eq (K := K) hδ hg
    have hspread := beliefSpread_eq hδ hδ1.le hg hb.le hW
    have hσ : 0 < (1 - δ) / (1 + δ) * b :=
      mul_pos (div_pos (by linarith) (by linarith)) hb
    have hB : 0 < messageValue prior (experiment hδ hδ1.le hg hb.le hW) (payoff δ g K) 2 -
        priorValue prior (payoff δ g K) := by linarith
    refine lt_of_lt_of_le ?_ (hc ⟨_, _, inferInstance, inferInstance, inferInstance, prior,
      experiment hδ hδ1.le hg hb.le hW, payoff δ g K, fun _ ↦ by norm_num [prior],
      by norm_num [prior], payoff_mem hδ hδ1.le hg, hB, ?_, rfl⟩)
    · rw [lt_div_iff₀ hB]
      set B := messageValue prior (experiment hδ hδ1.le hg hb.le hW) (payoff δ g K) 2 -
        priorValue prior (payoff δ g K)
      set G := (1 - δ) * (1 + K * (1 - 1 / g)) with hG
      have hG0 : 0 < G := by
        have h1 : 1 / g ≤ 1 := (div_le_one hg0).2 hg
        have h2 : 0 ≤ (K : ℝ) * (1 - 1 / g) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        exact mul_pos (by linarith) (by linarith)
      have hB1 : B ≤ b / (1 + δ) := by simp only [B]; linarith
      calc t * B < 2 * G * B := by gcongr
        _ ≤ 2 * G * (b / (1 + δ)) := by gcongr
        _ = 2 * ((1 - δ) / (1 + δ) * b * (1 + K * (1 - 1 / g))) := by rw [hG]; ring
        _ ≤ _ := by linarith
    · rw [hspread, hgK]
      calc b * (r * ((1 - δ) / (1 + δ))) = r * ((1 - δ) / (1 + δ) * b) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_lt_one.trans hr).le
          linarith

end MathEconLib.Decision
