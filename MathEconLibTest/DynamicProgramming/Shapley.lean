/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for the finite Shapley operator. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming MathEconLib.Probability NNReal

universe u v

variable {S : Type v} {X Y : Type u} (G : FiniteShapleyGame S X Y)
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

example (β : ℝ≥0) (v : S → ℝ) (s : S) (p : FinDist X) :
    G.expectedStagePayoff β v s p (G.stageSaddle β v s 1) ≤ G.shapley β v s :=
  G.expectedStagePayoff_le_shapley β v s p

example (β : ℝ≥0) (v : S → ℝ) (s : S) (q : FinDist Y) :
    G.shapley β v s ≤ G.expectedStagePayoff β v s (G.stageSaddle β v s 0) q :=
  G.shapley_le_expectedStagePayoff β v s q

variable [Fintype S]

example (β : ℝ≥0) (v w : S → ℝ) :
    ‖G.shapley β v - G.shapley β w‖ ≤ (β : ℝ) * ‖v - w‖ :=
  G.norm_shapley_sub_le β v w

example (β : ℝ≥0) (hβ : β < 1) : ContractingWith β (G.shapley β) :=
  G.shapley_contractingWith β hβ

example (β : ℝ≥0) (hβ : β < 1) :
    G.shapley β (G.gameValue β hβ) = G.gameValue β hβ :=
  G.shapley_gameValue β hβ

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (hv : G.shapley β v = v) :
    v = G.gameValue β hβ :=
  G.eq_gameValue β hβ hv

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - G.gameValue β hβ‖ ≤ ‖v - G.shapley β v‖ / (1 - (β : ℝ)) :=
  G.norm_sub_gameValue_le β hβ v

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖(G.shapley β)^[n] v - G.gameValue β hβ‖ ≤
      ‖v - G.shapley β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) :=
  G.norm_iterate_sub_gameValue_le β hβ v n

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (G.shapley β)^[n] v) Filter.atTop
      (nhds (G.gameValue β hβ)) :=
  G.tendsto_iterate_gameValue β hβ v

example (β : ℝ≥0) (v : S → ℝ) (s : S) (p : FinDist X) (q : FinDist Y) :
    G.expectedStagePayoff β v s p (G.stageSaddle β v s 1) ≤ G.shapley β v s ∧
      G.shapley β v s ≤ G.expectedStagePayoff β v s (G.stageSaddle β v s 0) q :=
  G.shapley_two_sided_bounds β v s p q

example (β : ℝ≥0) (hβ : β < 1) :
    ∃! v : S → ℝ, G.shapley β v = v ∧
      (∀ u : S → ℝ, ‖u - v‖ ≤ ‖u - G.shapley β u‖ / (1 - (β : ℝ))) ∧
      ∀ (u : S → ℝ) (n : ℕ),
        ‖(G.shapley β)^[n] u - v‖ ≤
          ‖u - G.shapley β u‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) :=
  G.existsUnique_fixedPoint_and_bounds β hβ
