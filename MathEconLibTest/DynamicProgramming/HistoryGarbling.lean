/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public signature and the fully observed stochastic Bellman consumer. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.DynamicProgramming
open HistoryGarbling

variable {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]

/-- Use the actual native controlled transition row and common feasible menu. The fine signal
is the next state, and the coarse controller sees a garbling of that report. -/
example [DecidableEq X] (M : StochasticBellman.Model X A) (menu : Finset A)
    (fallback : A) (hf : fallback ∈ menu) (hmenu : ∀ x, M.menu x = menu)
    (σ : List (A × Z) → FinDist A) (κ : A → X → FinDist Z)
    (hσ : ∀ g a, a ∉ menu → (σ g).pmf a = 0) :
    ∃ τ : List (A × X) → FinDist A,
      (∀ x h a, a ∉ M.menu x → (τ h).pmf a = 0) ∧
      ∀ x t, fineTrajectoryMass M.row (fun _ x' ↦ FinDist.pure x') τ [] x t =
        simulatedTrajectoryMass M.row (fun _ x' ↦ FinDist.pure x') σ κ [] x t := by
  obtain ⟨τ, hτ, hpath⟩ := exists_behavioral_lift fallback M.row
    (fun _ x' ↦ FinDist.pure x') σ κ menu hf hσ
  refine ⟨τ, ?_, hpath⟩
  intro x h a ha
  exact hτ h a (by simpa only [hmenu x] using ha)
