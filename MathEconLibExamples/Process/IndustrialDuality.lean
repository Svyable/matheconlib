/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Slater
public import MathEconLibExamples.Process.ResourcePlants
import Mathlib.Tactic.Linarith

/-!
# Industrial duality

Combine finite Slater prices and the plant model. Compare simultaneous changes
in several resource budgets using the two supporting price vectors.
-/

@[expose] public section

namespace MathEconLibExamples.IndustrialDuality

open MathEconLibExamples.ResourcePlants

/-- Plant choices, common resource prices and the attained dual optimum. -/
theorem industrial_duality {I R : Type*} [Fintype I] [Fintype R]
    (v : I → ℝ → ℝ) (A : R → I → ℝ) (b : R → ℝ) (c : I → ℝ)
    (hc : 0 ≤ c) (hb : ∀ j, 0 < b j)
    (ho : ∀ i, ContinuousOn (v i) (Set.Icc 0 (c i)))
    (hv : ∀ i, ConcaveOn ℝ (Set.Icc 0 (c i)) (v i)) :
    let P := program v A b
    ∃ x ∈ box c ∩ P.feasible, ∃ p : R → ℝ, (∀ j, 0 ≤ p j) ∧
      (∀ j, p j * P.ineq j x = 0) ∧ IsMaxOn P.objective (box c ∩ P.feasible) x ∧
      (∀ i, ∀ t ∈ Set.Icc 0 (c i),
        v i t - charge A p i * t ≤ v i (x i) - charge A p i * x i) ∧
      IsLeast {u : ℝ | ∃ q : R → ℝ, (∀ j, 0 ≤ q j) ∧
        ∀ y ∈ box c, P.lagrangian q 0 y ≤ u} (P.objective x) := by
  intro P
  have strict := strict_zero hc hb v A
  obtain ⟨z, hz, hs⟩ := strict
  obtain ⟨x, hx, best⟩ := (compact c v A b).exists_isMaxOn
    ⟨z, hz, fun j ↦ (hs j).le, nofun⟩ (continuous_value ho A b)
  have hf := objective_concave hv A b
  have hg := slack_concave v A b c
  obtain ⟨p, hp, cs, hmax⟩ := P.exists_prices_of_slater hf hg ⟨z, hz, hs⟩ hx best
  exact ⟨x, hx, p, hp, cs, best, (local_iff hx.1).mp hmax,
    P.strong_duality_of_slater hf hg ⟨z, hz, hs⟩ hx best⟩

/-- Optimal resource prices at both operating points bound the change in welfare. -/
theorem two_sided {I R : Type*} [Fintype I] [Fintype R]
    {v : I → ℝ → ℝ} {A : R → I → ℝ} {b d p q : R → ℝ} {c x y : I → ℝ}
    (hx : x ∈ box c ∩ (program v A b).feasible)
    (hy : y ∈ box c ∩ (program v A d).feasible)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hs : ∀ j, p j * (program v A b).ineq j x = 0)
    (ht : ∀ j, q j * (program v A d).ineq j y = 0)
    (hl : IsMaxOn ((program v A b).lagrangian p 0) (box c) x)
    (hk : IsMaxOn ((program v A d).lagrangian q 0) (box c) y) :
    (∑ j, q j * (d j - b j)) ≤ (program v A d).objective y - (program v A b).objective x ∧
    (program v A d).objective y - (program v A b).objective x ≤ ∑ j, p j * (d j - b j) := by
  refine ⟨?_, resource_bound hx hp hs hl hy⟩
  have h := resource_bound hy hq ht hk hx
  simp only [mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

end MathEconLibExamples.IndustrialDuality
