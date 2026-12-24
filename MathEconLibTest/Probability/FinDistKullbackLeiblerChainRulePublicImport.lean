/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Two-stage divergence chain rule and Pinsker through the public import

Compile-time pins for `MathEconLib.Probability.FinDist.KullbackLeiblerChainRule` and
`MathEconLib.Probability.FinDist.Pinsker`, reached only through the public root `MathEconLib`.
The examples record the two-stage chain rule with its exact support condition, Hoeffding's lemma
on a finite distribution, support-form Pinsker for the shared total variation `FinDist.tv`, the
Pinsker payoff certificate, the unreachable-stage boundary (a second-stage support failure after
a first-stage outcome that never occurs costs nothing), and the reachable-stage falsifier (the
same failure after an outcome that occurs makes the divergence infinite).
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability
open scoped ENNReal

/-! ### Public-import pins -/

section Pins

variable {α β : Type*} [Fintype α] [Fintype β]

example (μ : FinDist α) (κ : α → FinDist β) (a : α) (b : β) :
    (FinDist.compProd μ κ).pmf (a, b) = μ.pmf a * (κ a).pmf b :=
  FinDist.compProd_pmf μ κ a b

example (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α) (ρ : α → FinDist β) :
    (FinDist.compProd μ κ).support ⊆ (FinDist.compProd ν ρ).support ↔
      μ.support ⊆ ν.support ∧ ∀ a ∈ μ.support, (κ a).support ⊆ (ρ a).support :=
  FinDist.compProd_support_subset_iff μ κ ν ρ

example (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α) (ρ : α → FinDist β)
    (h : (FinDist.compProd μ κ).support ⊆ (FinDist.compProd ν ρ).support) :
    FinDist.klDivReal (FinDist.compProd μ κ) (FinDist.compProd ν ρ) h =
      FinDist.klDivReal μ ν ((FinDist.compProd_support_subset_iff μ κ ν ρ).1 h).1 +
        μ.expect fun a ↦ (FinDist.klDiv (κ a) (ρ a)).toReal :=
  FinDist.klDivReal_compProd μ κ ν ρ h

example (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α) (ρ : α → FinDist β) :
    FinDist.klDiv (FinDist.compProd μ κ) (FinDist.compProd ν ρ) =
      FinDist.klDiv μ ν + ∑ a, ENNReal.ofReal (μ.pmf a) * FinDist.klDiv (κ a) (ρ a) :=
  FinDist.klDiv_compProd μ κ ν ρ

example (d : FinDist α) {g : α → ℝ} {m M : ℝ} (hg : ∀ a, g a ∈ Set.Icc m M) (t : ℝ) :
    Real.log (d.expect fun a ↦ Real.exp (t * g a)) ≤
      t * d.expect g + (M - m) ^ 2 * t ^ 2 / 8 :=
  FinDist.log_expect_exp_le d hg t

example (p q : FinDist α) (h : p.support ⊆ q.support) {g : α → ℝ}
    (hg : ∀ a, g a ∈ Set.Icc 0 1) :
    2 * (p.expect g - q.expect g) ^ 2 ≤ FinDist.klDivReal p q h :=
  FinDist.two_mul_sq_expect_sub_le_klDivReal h hg

example (p q : FinDist α) (h : p.support ⊆ q.support) :
    2 * p.tv q ^ 2 ≤ FinDist.klDivReal p q h :=
  FinDist.two_mul_tv_sq_le_klDivReal p q h

example (p q : FinDist α) (h : p.support ⊆ q.support) :
    p.tv q ≤ Real.sqrt (FinDist.klDivReal p q h / 2) :=
  FinDist.tv_le_sqrt_klDivReal_div_two p q h

example (p q : FinDist α) (h : p.support ⊆ q.support) {f : α → ℝ} {d : ℝ}
    (hf : ∀ x y, f x - f y ≤ d) :
    |p.expect f - q.expect f| ≤ d * Real.sqrt (FinDist.klDivReal p q h / 2) :=
  FinDist.abs_expect_sub_le_mul_sqrt_klDivReal p q h hf

end Pins

/-! ### Boundary and falsifier -/

/-- **Unreachable-history boundary.** The second stage of `ρ` puts zero mass on `true` after a
first-stage `false`, where the second stage of `κ` puts all its mass, yet the joint support
condition holds: the first stage never draws `false`. -/
example :
    (FinDist.compProd (FinDist.pure true) fun _ : Bool ↦ FinDist.pure true).support ⊆
        (FinDist.compProd (FinDist.pure true) fun a : Bool ↦ FinDist.pure a).support ∧
      ¬ (FinDist.pure true : FinDist Bool).support ⊆ (FinDist.pure false).support := by
  refine ⟨(FinDist.compProd_support_subset_iff _ _ _ _).2
    ⟨Finset.Subset.refl _, fun a ha ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [FinDist.support_pure, Finset.mem_singleton] at ha
    subst ha
    exact Finset.Subset.refl _
  · have : true ∈ (FinDist.pure false).support :=
      h (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
    rw [FinDist.support_pure, Finset.mem_singleton] at this
    cases this

/-- On the unreachable-history boundary the two joint laws coincide, so the divergence is zero. -/
example :
    FinDist.klDiv (FinDist.compProd (FinDist.pure true) fun _ : Bool ↦ FinDist.pure true)
      (FinDist.compProd (FinDist.pure true) fun a : Bool ↦ FinDist.pure a) = 0 := by
  rw [FinDist.klDiv_eq_zero_iff]
  refine FinDist.ext _ _ fun x ↦ ?_
  rcases x with ⟨a, b⟩
  rw [FinDist.compProd_pmf, FinDist.compProd_pmf]
  cases a <;> cases b <;> simp

/-- **Reachable-history falsifier.** If the support failure happens at a history the first law
reaches, the joint divergence is `⊤`, and no finite payoff certificate follows. -/
example :
    FinDist.klDiv (FinDist.compProd (FinDist.pure true) fun _ : Bool ↦ FinDist.pure true)
      (FinDist.compProd (FinDist.pure true) fun _ : Bool ↦ FinDist.pure false) = ⊤ := by
  refine FinDist.klDiv_of_not_support_subset fun h ↦ ?_
  have h2 : (FinDist.pure true : FinDist Bool).support ⊆ (FinDist.pure false).support :=
    ((FinDist.compProd_support_subset_iff _ _ _ _).1 h).2 true
      (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
  have : true ∈ (FinDist.pure false).support :=
    h2 (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
  rw [FinDist.support_pure, Finset.mem_singleton] at this
  cases this
