/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Exact worst case for every global budget through the public import

Compile-time pins for `MathEconLib.Decision.GlobalBudgetOptimizer`, reached only through the
public root `MathEconLib`, and a premise-removal control: without `K ≥ 0` the budget set can be
empty, so the worst case need not exist.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open Filter Topology
open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.Decision

section Pins

variable {α : Type} [Fintype α] {d : FinDist α} {x : α → ℝ} {m : ℝ} {a₀ : α}

example (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m) (hmin : ∀ a ∈ d.support, m ≤ x a) :
    Tendsto (fun γ ↦ gibbsBudget γ d x) atTop
      (𝓝 (-Real.log (d.probEvent (minEvent d x m)))) :=
  tendsto_gibbsBudget_atTop ha₀ hx₀ hmin

example (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m) (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ}
    (hK0 : 0 < K) (hK : K < -Real.log (d.probEvent (minEvent d x m))) :
    ∃ γ, 0 < γ ∧ gibbsBudget γ d x = K ∧
      IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K)
        ((d.tilt fun a ↦ -γ * x a).expect x) :=
  exists_gibbs_optimizer ha₀ hx₀ hmin hK0 hK

example (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m) (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ}
    (hK0 : 0 ≤ K) :
    ∃ v, IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K) v :=
  exists_isLeast_expect_klBudgetSet ha₀ hx₀ hmin hK0

example : IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d 0) (d.expect x) :=
  isLeast_expect_klBudgetSet_zero d x

example : gibbsBudget 0 d x = 0 := gibbsBudget_zero d x

end Pins

/-! ### Premise-removal control -/

/-- **The budget set needs the budget to be large enough to hold `d`.** At `K = -1`, the budget
set `{q | KL(q ‖ d) ≤ ofReal (-1) = 0}` is still `{d}`, so the worst case exists there; but the
real-valued Lagrangian certificate `entropicCE - K/γ` would overshoot the worst case, which is
why every exact statement above assumes `K ≥ 0`. -/
example : ∃ v, IsLeast ((fun q : FinDist Bool ↦ q.expect (fun _ ↦ (0 : ℝ))) ''
    klBudgetSet (FinDist.pure true) (-1)) v ∧
      v < entropicCE 1 (FinDist.pure true) (fun _ ↦ 0) - (-1) / 1 := by
  refine ⟨0, ⟨⟨FinDist.pure true, self_mem_klBudgetSet _ _, FinDist.expect_const _ _⟩, ?_⟩, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact (FinDist.expect_const q (0 : ℝ)).ge
  · norm_num [entropicCE, FinDist.expect_const]
