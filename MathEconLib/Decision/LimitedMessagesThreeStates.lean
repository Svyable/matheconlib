/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Decision.LimitedMessages
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Three states already attain the guaranteed share

`share_mul_gain_le_messageValue_sub` says that `k` messages about `m` signals
keep at least the fraction `(k - 1) / m` of the gain from information.
`exists_three_states_attaining_share` shows that this cannot be improved even
when there are only three states and all payoffs lie in `[0, 1]`: the number of
signals, not the number of states, sets the share.

The signals have posteriors on a strictly convex curve and each bet is a
tangent line to the curve, lifted slightly, so that it wins at one signal and
loses at every other.  Two states leave no room for this construction, and there
the loss is only logarithmic (`experimentValue_sub_le_oneBit`).
-/

@[expose] public section

namespace MathEconLib.Decision

open Finset

namespace ThreeStates

/-- Joint weights of signal `j` and the three states: signals are equally likely and the
posteriors `(x / 2, x ^ 2 / 2, 1 - x / 2 - x ^ 2 / 2)`, `x = j / m`, lie on a parabola. -/
noncomputable def joint (m : ℕ) (j : Fin m) (θ : Fin 3) : ℝ :=
  ![(j / m : ℝ) / 2, (j / m : ℝ) ^ 2 / 2, 1 - (j / m : ℝ) / 2 - (j / m : ℝ) ^ 2 / 2] θ / m

/-- Payoffs in `[0, 1]`: the safe action pays `1 / 2`; bet `i` is tangent to the parabola at
the posterior of signal `i`, lifted by `1 / (2 * m ^ 2)`. -/
noncomputable def payoff (m : ℕ) (θ : Fin 3) : Option (Fin m) → ℝ
  | none => 1 / 2
  | some i => 1 / 2 + (1 / (2 * (m : ℝ) ^ 2) - (i / m : ℝ) ^ 2 +
      ![4 * (i / m : ℝ), -2, 0] θ) / 8

variable {m : ℕ}

theorem ratio_mem (j : Fin m) : (0 : ℝ) ≤ j / m ∧ (j / m : ℝ) ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast j.2.le) (by positivity)⟩

theorem joint_nonneg (j : Fin m) (θ : Fin 3) : 0 ≤ joint m j θ := by
  obtain ⟨h0, h1⟩ := ratio_mem j
  refine div_nonneg ?_ (by positivity)
  fin_cases θ
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  · simp only [Fin.reduceFinMk, Matrix.cons_val]; nlinarith

theorem sum_joint_pos (hm : 2 ≤ m) (θ : Fin 3) : 0 < ∑ j, joint m j θ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlt : (1 : ℝ) / m < 1 := (div_lt_one hm0).2 (by exact_mod_cast hm)
  have h1 : (0 : ℝ) < 1 / m := by positivity
  refine Finset.sum_pos' (fun j _ ↦ joint_nonneg j θ) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  refine div_pos ?_ hm0
  fin_cases θ
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Nat.cast_one]; linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one]; positivity
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_one]; nlinarith

theorem payoff_mem (hm : 2 ≤ m) (θ : Fin 3) (a : Option (Fin m)) :
    payoff m θ a ∈ Set.Icc (0 : ℝ) 1 := by
  cases a with
  | none => constructor <;> norm_num [payoff]
  | some i =>
    obtain ⟨h0, h1⟩ := ratio_mem i
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hc0 : (0 : ℝ) < 1 / (2 * (m : ℝ) ^ 2) := by positivity
    have hc1 : 1 / (2 * (m : ℝ) ^ 2) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    simp only [payoff, Set.mem_Icc]
    generalize (i / m : ℝ) = x at *
    generalize 1 / (2 * (m : ℝ) ^ 2) = c at *
    fin_cases θ
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; constructor <;> nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; constructor <;> nlinarith

/-- The prior of the three-state example. -/
noncomputable def prior (m : ℕ) (θ : Fin 3) : ℝ := ∑ j, joint m j θ

theorem sum_prior (hm : 2 ≤ m) : ∑ θ, prior m θ = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [prior]
  rw [Finset.sum_comm]
  have h (j : Fin m) : ∑ θ, joint m j θ = 1 / m := by
    simp only [joint, Fin.sum_univ_three, Matrix.cons_val]
    ring
  simp [h, hm0]

/-- The experiment of the three-state example, with `m` signals. -/
noncomputable def experiment (hm : 2 ≤ m) : FiniteExperiment (Fin 3) (Fin m) :=
  .ofJoint (joint m) joint_nonneg (sum_joint_pos hm)

theorem signalPayoff_none (hm : 2 ≤ m) (j : Fin m) :
    signalPayoff (prior m) (experiment hm) (payoff m) j none = 1 / (2 * m) := by
  refine (signalPayoff_ofJoint ..).trans ?_
  simp only [joint, payoff, Fin.sum_univ_three, Matrix.cons_val]
  ring

theorem signalPayoff_some (hm : 2 ≤ m) (j i : Fin m) :
    signalPayoff (prior m) (experiment hm) (payoff m) j (some i) =
      1 / (2 * m) + (1 / (2 * (m : ℝ) ^ 2) - ((i : ℝ) - j) ^ 2 / (m : ℝ) ^ 2) / (8 * m) := by
  refine (signalPayoff_ofJoint ..).trans ?_
  simp only [joint, payoff, Fin.sum_univ_three, Matrix.cons_val]
  ring

end ThreeStates

open ThreeStates in
/-- **Three states already attain the guaranteed share, with bounded payoffs.** For every
`m ≥ 2` there is a decision problem with three states, payoffs in `[0, 1]` and `m` signals in
which the signals are worth `1 / (16 m ^ 2)` and `k < m` messages are worth exactly the
fraction `(k - 1) / m` of that. With one bit (`k = 2`) the gain drops from `1 / (16 m ^ 2)` to
`1 / (16 m ^ 3)`. -/
theorem exists_three_states_attaining_share {m : ℕ} (hm : 2 ≤ m) :
    ∃ (p : Fin 3 → ℝ) (E : FiniteExperiment (Fin 3) (Fin m))
      (u : Fin 3 → Option (Fin m) → ℝ),
      (∀ θ, 0 < p θ) ∧ ∑ θ, p θ = 1 ∧ (∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1) ∧
      experimentValue p E u - priorValue p u = 1 / (16 * (m : ℝ) ^ 2) ∧
      ∀ k, 0 < k → k < m →
        messageValue p E u k - priorValue p u =
          ((k : ℝ) - 1) / m * (1 / (16 * (m : ℝ) ^ 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hγ : (0 : ℝ) ≤ 1 / (16 * (m : ℝ) ^ 3) := by positivity
  have hright (x : Fin m) : signalPayoff (prior m) (experiment hm) (payoff m) x (some x) =
      1 / (2 * m) + 1 / (16 * (m : ℝ) ^ 3) := by
    rw [signalPayoff_some]; field_simp; ring
  have hwrong (x i : Fin m) (hi : i ≠ x) :
      signalPayoff (prior m) (experiment hm) (payoff m) x (some i) ≤
        1 / (2 * m) - 1 / (16 * (m : ℝ) ^ 3) := by
    have hsq : (1 : ℝ) ≤ ((i : ℝ) - x) ^ 2 := by
      have h : ((i : ℕ) : ℤ) - (x : ℕ) ≠ 0 := by
        have := Fin.val_ne_of_ne hi
        omega
      have h2 : (1 : ℤ) ≤ (((i : ℕ) : ℤ) - (x : ℕ)) ^ 2 := by
        have := sq_pos_of_ne_zero h
        omega
      exact_mod_cast h2
    rw [signalPayoff_some]
    have h3 : 1 / (2 * (m : ℝ) ^ 2) - ((i : ℝ) - x) ^ 2 / (m : ℝ) ^ 2 ≤
        -(1 / (2 * (m : ℝ) ^ 2)) := by
      have : 1 / (m : ℝ) ^ 2 ≤ ((i : ℝ) - x) ^ 2 / (m : ℝ) ^ 2 := by gcongr
      have e : 1 / (m : ℝ) ^ 2 = 2 * (1 / (2 * (m : ℝ) ^ 2)) := by field_simp
      linarith
    have h4 : (1 / (2 * (m : ℝ) ^ 2) - ((i : ℝ) - x) ^ 2 / (m : ℝ) ^ 2) / (8 * m) ≤
        -(1 / (2 * (m : ℝ) ^ 2)) / (8 * m) := by gcongr
    have e : -(1 / (2 * (m : ℝ) ^ 2)) / (8 * m) = -(1 / (16 * (m : ℝ) ^ 3)) := by
      field_simp; ring
    linarith
  have hprior := priorValue_eq_of_bets (prior m) (experiment hm) (payoff m) hγ
    (signalPayoff_none hm) hright hwrong (by rw [Fintype.card_fin]; omega)
  refine ⟨prior m, experiment hm, payoff m, sum_joint_pos hm, sum_prior hm, payoff_mem hm,
    ?_, fun k hk hkm ↦ ?_⟩
  · rw [experimentValue_eq_of_bets _ _ _ hγ (signalPayoff_none hm) hright hwrong, hprior,
      Fintype.card_fin]
    field_simp; ring
  · rw [messageValue_eq_of_bets _ _ _ hγ (signalPayoff_none hm) hright hwrong hk
      (by rwa [Fintype.card_fin]), hprior]
    field_simp; ring

end MathEconLib.Decision
