/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.GameTheory.Strategic.ProfilePayoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A productivity ladder attains the full triangular drift term. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory.StrategicGame

namespace MathEconLibTest.ProfilePayoff

variable {m : ℕ}

private def advance (s : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min (s.val + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def rows (s : Fin (m + 1)) (_ : Fin 2 → Unit) :=
  FinDist.pure (advance s)

private noncomputable def profile (_ : Fin (m + 1)) (_ : Fin 2) := FinDist.pure ()

private def wage (s : Fin (m + 1)) : (Fin 2 → Unit) → ℝ := fun _ => s.val

private lemma earned (s : Fin (m + 1)) :
    (FinDist.productD (profile s)).expect (wage s) = (s.val : ℝ) :=
  FinDist.expect_const _ _

private lemma next (s : Fin (m + 1)) (v : Fin (m + 1) → ℝ) :
    (mixedTransitionRow (A := fun _ _ => Unit) rows profile s).expect v = v (advance s) := by
  rw [expect_mixedTransitionRow]
  simp only [rows, FinDist.expect_pure, FinDist.expect_const]

private lemma ladder (n : ℕ) (s : Fin (m + 1)) (room : s.val + n ≤ m) :
    profileTotal (A := fun _ _ => Unit) rows profile wage n s =
      (n : ℝ) * s.val + (n : ℝ) * (n - 1 : ℝ) / 2 := by
  induction n generalizing s with
  | zero => simp [profileTotal]
  | succ n ih =>
    have a : (advance s).val = s.val + 1 := min_eq_left (by omega)
    simp only [profileTotal]
    rw [next, ih (advance s) (by omega), a]
    simp only [earned, Nat.cast_succ]
    ring

-- Current wage is an exact one-step fit. Unit drift alone causes the entire error.
example (n : ℕ) :
    let total := profileTotal (A := fun (_ : Fin (n + 1)) _ => Unit) rows profile wage n 0
    total ≤ (n : ℝ) * (n - 1 : ℝ) / 2 ∧ total = (n : ℝ) * (n - 1 : ℝ) / 2 := by
  let g : Fin (n + 1) → ℝ := fun s => s.val
  have drift (s : Fin (n + 1)) :
      |(mixedTransitionRow (A := fun _ _ => Unit) rows profile s).expect g - g s| ≤ 1 := by
    rw [next, abs_le]
    have a : s.val ≤ (advance s).val := le_min (by omega) (Nat.le_of_lt_succ s.isLt)
    have b : (advance s).val ≤ s.val + 1 := min_le_left _ _
    dsimp only [g]
    have ha : (s.val : ℝ) ≤ (advance s).val := by exact_mod_cast a
    have hb : ((advance s).val : ℝ) ≤ s.val + 1 := by exact_mod_cast b
    constructor <;> linarith
  have h := profileTotal_error (A := fun _ _ => Unit) rows profile wage g (fun _ => 0)
    0 0 0 1 (by simp) drift (by simp [earned, g, FinDist.expect_const]) n 0
  constructor
  · simpa [g] using (abs_le.mp h).2
  · simpa using ladder n (0 : Fin (n + 1)) (by simp)

-- Different absorbing wage classes need not have a common long-run payoff.
example (n : ℕ) (hn : 0 < n) (s : Fin (m + 1)) :
    profileTotal (A := fun _ _ => Unit) (fun i _ => FinDist.pure i) profile wage n s / n =
      (s.val : ℝ) := by
  have h := profileAverage_error (A := fun _ _ => Unit) (fun i _ => FinDist.pure i)
    profile wage (fun i => (i.val : ℝ)) (fun _ => 0) 0 0 0 (by simp)
    (by simp [expect_mixedTransitionRow, FinDist.expect_pure, FinDist.expect_const])
    (by simp [earned, FinDist.expect_const]) hn s
  simpa only [sub_self, zero_div, add_zero, abs_nonpos_iff, sub_eq_zero] using h

end MathEconLibTest.ProfilePayoff
