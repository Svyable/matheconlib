/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Capped allocation with affine-quadratic costs: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the statements from #847:
the affine-quadratic cost, the doubly clipped candidate, the exact cost-gap identity, clipped
optimality, the characterization without target bounds, uniqueness, the endpoint targets, and the
reductions to the quadratic knapsack of #842. Labels range over any finite type, including an
empty one.

The execution application lives in `MathEconLibExamples/Optimization/LiquidationFees.lean`.
-/

open QuadraticKnapsack

universe u

namespace MathEconLibTest.Optimization.QuadraticKnapsackAffine

/-! ## Definitions -/

example : ∀ {ι : Type u} (η b c : ι → ℝ) (θ : ℝ) (k : ι),
    clippedAffine η b c θ k = min (c k) (max 0 ((θ - b k) / (2 * η k))) :=
  @clippedAffine_apply

example : ∀ {ι : Type u} [Fintype ι] (η b v : ι → ℝ),
    affineCost η b v = ∑ k, (η k * v k ^ 2 + b k * v k) :=
  fun _ _ _ ↦ rfl

example : ∀ {ι : Type u} [Fintype ι] (η b c : ι → ℝ) (X : ℝ) (v : ι → ℝ),
    IsAffineOptimal η b c X v ↔
      IsFeasible c X v ∧ IsMinOn (affineCost η b) {w | IsFeasible c X w} v :=
  fun _ _ _ _ _ ↦ Iff.rfl

/-! ## Cost-gap certificate -/

example : ∀ {ι : Type u} [Fintype ι] (η b v w : ι → ℝ) (θ : ℝ), ∑ k, w k = ∑ k, v k →
    affineCost η b w - affineCost η b v =
      ∑ k, η k * (w k - v k) ^ 2 + ∑ k, (2 * η k * v k + b k - θ) * (w k - v k) :=
  @affineCost_sub_affineCost_eq

example : ∀ {ι : Type u} [Fintype ι] {η b c w : ι → ℝ} {θ : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ w k) → (∀ k, w k ≤ c k) → ∑ k, w k = ∑ k, clippedAffine η b c θ k →
    ∑ k, η k * (w k - clippedAffine η b c θ k) ^ 2 ≤
      affineCost η b w - affineCost η b (clippedAffine η b c θ) :=
  @sum_sq_le_affineCost_sub

/-! ## Clipped optimality, characterization and uniqueness -/

example : ∀ {ι : Type u} [Fintype ι] {η b c : ι → ℝ} {θ X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → ∑ k, clippedAffine η b c θ k = X →
    IsAffineOptimal η b c X (clippedAffine η b c θ) :=
  @isAffineOptimal_clippedAffine

example : ∀ {ι : Type u} [Fintype ι] {η b c : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ X → X ≤ ∑ k, c k → ∃ θ, ∑ k, clippedAffine η b c θ k = X :=
  @exists_multiplier_affine

example : ∀ {ι : Type u} [Fintype ι] {η b c v : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) →
    (IsAffineOptimal η b c X v ↔
      ∃ θ, ∑ k, clippedAffine η b c θ k = X ∧ v = clippedAffine η b c θ) :=
  @isAffineOptimal_iff

example : ∀ {ι : Type u} [Fintype ι] {η b c : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ X → X ≤ ∑ k, c k → ∃! v, IsAffineOptimal η b c X v :=
  @existsUnique_isAffineOptimal

/-! ## Endpoint targets -/

example : ∀ {ι : Type u} [Fintype ι] (η b : ι → ℝ) {c : ι → ℝ}, (∀ k, 0 ≤ c k) →
    IsAffineOptimal η b c 0 0 :=
  @isAffineOptimal_zero

example : ∀ {ι : Type u} [Fintype ι] (η b : ι → ℝ) {c : ι → ℝ}, (∀ k, 0 ≤ c k) →
    IsAffineOptimal η b c (∑ k, c k) c :=
  @isAffineOptimal_cap

/-! ## Reductions to the quadratic knapsack -/

example : ∀ {ι : Type u} {η c : ι → ℝ} {μ : ℝ}, (∀ k, 0 < η k) → 0 ≤ μ →
    clippedAffine η 0 c (2 * μ) = clipped η c μ :=
  @clippedAffine_zero_two_mul

example : ∀ {ι : Type u} [Fintype ι] {η c v : ι → ℝ} {X : ℝ},
    IsAffineOptimal η 0 c X v ↔ IsOptimal η c X v :=
  @isAffineOptimal_zero_iff

example : ∀ {ι : Type u} [Fintype ι] (η v : ι → ℝ) (β : ℝ),
    affineCost η (fun _ ↦ β) v = cost η v + β * ∑ k, v k :=
  @affineCost_const

example : ∀ {ι : Type u} [Fintype ι] {η c v : ι → ℝ} {X β : ℝ},
    IsAffineOptimal η (fun _ ↦ β) c X v ↔ IsOptimal η c X v :=
  @isAffineOptimal_const_iff

/-! ## Empty label type -/

example : ∃! v, IsAffineOptimal (fun _ : Empty ↦ (1 : ℝ)) (fun _ ↦ 5) (fun _ ↦ 0) 0 v :=
  existsUnique_isAffineOptimal (fun _ ↦ one_pos) (fun _ ↦ le_rfl) le_rfl (by simp)

end MathEconLibTest.Optimization.QuadraticKnapsackAffine
