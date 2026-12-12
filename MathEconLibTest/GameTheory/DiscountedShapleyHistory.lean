/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Two distinct histories project to the same state but have different rewards.
The lower certificate must not require those rewards to factor through the state. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory.ShapleyTrace

private noncomputable def law (d : FinDist Bool) (_ : ℕ) : FinDist Bool := d
private def state (_ : ℕ) (_ : Bool) : Unit := ()
private noncomputable def row (_ : ℕ) (_ : Bool) : FinDist Unit := FinDist.pure ()
private def reward (_ : ℕ) (h : Bool) : ℝ := if h then 1 else 2

example (d : FinDist Bool) :
    (2 : ℝ) ≤ ∑' t : ℕ, (1 / 2 : ℝ)^t * d.expect (reward t) := by
  have hflow : ∀ t, historyStateMarginal (law d) state (t + 1) =
      FinDist.finMixture (law d t) (row t) := by
    intro t
    rfl
  have hr : ∀ t h, |reward t h| ≤ (2 : ℝ) := by
    intro t h
    cases h <;> norm_num [reward]
  have hs : ∀ t h, (2 : ℝ) ≤ reward t h + (1 / 2 : ℝ) *
      (row t h).expect (fun _ ↦ 2) := by
    intro t h
    cases h <;> norm_num [reward, row, FinDist.expect_pure]
  have z := history_discounted_lower (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (law d) state row reward (fun _ ↦ 2) hflow hr hs
  simpa only [law, FinDist.expect_const] using z

open MathEconLib.GameTheory.StrategicGame

/-- Public history retains the realized action, even if both successors coincide. -/
example (h : PlayHistory Unit (fun _ _ ↦ Bool) 0) :
    extendPlayHistory 0 h (fun _ ↦ false) () ≠
      extendPlayHistory 0 h (fun _ ↦ true) () := by
  intro he
  have hx := congrArg (fun k : PlayHistory Unit (fun _ _ ↦ Bool) 1 ↦ k.2.2.1 0) he
  change false = true at hx
  contradiction

/-- The history-dependent game value is unique without assuming a Bellman equation. -/
example {S : Type*} [Fintype S] {A : S → Fin 2 → Type*}
    [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (P : ∀ s, (∀ i, A s i) → FinDist S) (r : ∀ s, (∀ i, A s i) → ℝ)
    (β : NNReal) (hβ : β < 1) :
    ∃! w : S → ℝ, HasPublicHistoryValue P r β w :=
  existsUnique_publicHistoryGameValue P r β hβ

/-- The constructed history process satisfies its marginal consistency, for every strategy. -/
example {S : Type*} [Fintype S] {A : S → Fin 2 → Type*}
    [∀ s i, Fintype (A s i)] (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : HistoryProfile A) (μ : FinDist S) (n : ℕ) :
    historyStateMarginal (publicPlayLaw P σ μ) playHistoryState (n + 1) =
      FinDist.finMixture (publicPlayLaw P σ μ n) (historyTransition P σ n) :=
  publicPlayLaw_flow P σ μ n
