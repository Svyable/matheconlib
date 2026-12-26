/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Public signatures and a fully pooled state claim. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [DecidableEq Θ]
  [Fintype A] [Nonempty A]

example (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (h : ∀ t x y, decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y) =
      decisionValue π P (midpointTest π P t x y)) (u : A → Θ → ℝ) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u = decisionValue π P u :=
  decisionValue_garble_eq_of_midpointTests π P M h u

example (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z) (u : A → Θ → ℝ)
    (h : decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u < decisionValue π P u) :
    ∃ t x y, decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y) <
      decisionValue π P (midpointTest π P t x y) :=
  exists_midpointTest_of_decisionValue_garble_lt π P M u h

/-- A fair state claim against half a unit in cash loses one quarter under pooling. -/
example :
    let u := midpointTest FinDist.uniform FinDist.pure true true false
    let M := fun _ : Bool ↦ FinDist.pure false
    decisionValue FinDist.uniform FinDist.pure u -
      decisionValue FinDist.uniform (fun y ↦ FinDist.finMixture (FinDist.pure y) M) u = 1 / 4 := by
  intro u M
  rw [decisionValue_sub_garble_eq_sum_min]
  norm_num [u, M, signalPayoff, midpointTest, FinDist.uniform_pmf, FinDist.pure_pmf,
    max_def, min_def]
