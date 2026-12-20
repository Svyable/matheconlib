/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.StochasticContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-horizon payoff certificates for a fixed mixed profile

A trial gain g may depend on the initial state, as in a game with several
absorbing classes. Its one-step drift costs δ per remaining period. A separate
error ε in the bias equation costs ε per stage. Neither bound requires mixing.

This is a fixed-profile calculation following the continuation model of #578.
OpenAI math family 104 (mean-payoff games) motivates the question. There is no
strategy search or assertion of equilibrium here.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {S : Type*} [Fintype S] {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)]
    (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
    (r : ∀ s, (∀ i, A s i) → ℝ)

/-- Expected cumulative reward over n stages with zero terminal reward. -/
def profileTotal : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => (FinDist.productD (σ s)).expect (r s) +
      (mixedTransitionRow P σ s).expect (profileTotal n)

/-- A one-step gain drift δ and bias residual ε certify every finite horizon.
The centering constant c lets callers use half the bias range as B. -/
theorem profileTotal_error (g h : S → ℝ) (c B ε δ : ℝ)
    (terminal : ∀ s, |h s - c| ≤ B)
    (drift : ∀ s, |(mixedTransitionRow P σ s).expect g - g s| ≤ δ)
    (bias : ∀ s, |(FinDist.productD (σ s)).expect (r s) +
      (mixedTransitionRow P σ s).expect h - (g s + h s)| ≤ ε)
    (n : ℕ) (s : S) :
    |profileTotal P σ r n s - (n * g s + h s - c)| ≤
      B + n * ε + (n : ℝ) * (n - 1 : ℝ) / 2 * δ := by
  induction n generalizing s with
  | zero => simpa [profileTotal, abs_sub_comm c] using terminal s
  | succ n ih =>
    let K := mixedTransitionRow P σ s
    let v : S → ℝ := fun i => (n : ℝ) * g i + h i - c
    have hv : K.expect v = (n : ℝ) * K.expect g + K.expect h - c := by
      change K.expect (((n : ℝ) • g + h) + fun _ => -c) = _
      rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_smul,
        FinDist.expect_const, smul_eq_mul, sub_eq_add_neg]
    have step := K.abs_expect_sub_le_of_forall (profileTotal P σ r n) v ih
    rw [hv] at step
    have d := drift s
    have b := bias s
    simp only [profileTotal, Nat.cast_succ]
    apply abs_le.mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    constructor
    · linarith only [(abs_le.mp step).1, (abs_le.mp b).1,
        mul_le_mul_of_nonneg_left (abs_le.mp d).1 hn]
    · linarith only [(abs_le.mp step).2, (abs_le.mp b).2,
        mul_le_mul_of_nonneg_left (abs_le.mp d).2 hn]

/-- When the gain is harmonic under the profile, the average payoff error
is at most the bias residual plus the bias range divided by the horizon. -/
theorem profileAverage_error (g h : S → ℝ) (lo hi ε : ℝ)
    (bounds : ∀ s, lo ≤ h s ∧ h s ≤ hi)
    (harmonic : ∀ s, (mixedTransitionRow P σ s).expect g = g s)
    (bias : ∀ s, |(FinDist.productD (σ s)).expect (r s) +
      (mixedTransitionRow P σ s).expect h - (g s + h s)| ≤ ε)
    {n : ℕ} (hn : 0 < n) (s : S) :
    |profileTotal P σ r n s / n - g s| ≤ ε + (hi - lo) / n := by
  have bound (i : S) : |h i - (hi + lo) / 2| ≤ (hi - lo) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [(bounds i).1, (bounds i).2]
  have step := profileTotal_error P σ r g h _ _ ε 0 bound
    (fun i => by rw [harmonic, sub_self, abs_zero]) bias n s
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn',
    add_mul, div_mul_cancel₀ _ hn'.ne', abs_le]
  constructor <;> linarith only [(abs_le.mp step).1, (abs_le.mp step).2,
    (bounds s).1, (bounds s).2]

end MathEconLib.GameTheory.StrategicGame
