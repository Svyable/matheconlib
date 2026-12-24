/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Adaptive path divergence through the public import

Compile-time pins for `MathEconLib.Probability.FinDist.PathDivergence`, reached only through the
public root `MathEconLib`. The examples record the two-stage and path chain rules, the exact
support conditions, support-form Pinsker, the trajectory payoff certificates, the
unreachable-history boundary (a one-step support failure at a history that `p` never reaches
costs nothing), and the reachable-history falsifier (the same failure at a reachable history
makes the divergence infinite).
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

example (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α) (ρ : α → FinDist β) :
    FinDist.klDiv (FinDist.compProd μ κ) (FinDist.compProd ν ρ) =
      FinDist.klDiv μ ν + ∑ a, ENNReal.ofReal (μ.pmf a) * FinDist.klDiv (κ a) (ρ a) :=
  FinDist.klDiv_compProd μ κ ν ρ

example (p q : FinDist α) (h : p.support ⊆ q.support) :
    2 * tvDist p q ^ 2 ≤ FinDist.klDivReal p q h :=
  FinDist.two_mul_tvDist_sq_le_klDivReal p q h

example (p q : FinDist α) (h : p.support ⊆ q.support) :
    tvDist p q ≤ Real.sqrt (FinDist.klDivReal p q h / 2) :=
  FinDist.tvDist_le_sqrt_klDivReal_div_two p q h

example (p q : FinDist α) {u : α → ℝ} {m M : ℝ} (hu : ∀ a, u a ∈ Set.Icc m M) :
    |p.expect u - q.expect u| ≤ (M - m) * tvDist p q :=
  FinDist.abs_expect_sub_le_mul_tvDist p q hu

example (p q : FinDist α) : tvDist p q = p.tv q :=
  FinDist.tvDist_eq_tv p q

example (p q : FinDist α) (u : α → ℝ) {d : ℝ} (h : ∀ x y, u x - u y ≤ d) :
    p.expect u - q.expect u ≤ p.tv q * d :=
  p.expect_sub_le_tv_mul_of_span_le q u h

end Pins

section PathPins

variable {A : ℕ → Type} [∀ t, Fintype (A t)]

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    FinDist.klDiv (FinDist.pathLaw p n) (FinDist.pathLaw q n) =
      ∑ t ∈ Finset.range n, FinDist.expectedStepKL p q t :=
  FinDist.klDiv_pathLaw p q n

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    FinDist.klDiv (FinDist.pathLaw p n) (FinDist.pathLaw q n) ≠ ⊤ ↔
      ∀ t < n, ∀ h ∈ (FinDist.pathLaw p t).support, (p t h).support ⊆ (q t h).support :=
  FinDist.klDiv_pathLaw_ne_top_iff p q n

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (FinDist.pathLaw p n).support ⊆ (FinDist.pathLaw q n).support) :
    FinDist.klDivReal (FinDist.pathLaw p n) (FinDist.pathLaw q n) h =
      ∑ t ∈ Finset.range n,
        (FinDist.pathLaw p t).expect fun x ↦ (FinDist.klDiv (p t x) (q t x)).toReal :=
  FinDist.klDivReal_pathLaw p q n h

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (FinDist.pathLaw p n).support ⊆ (FinDist.pathLaw q n).support)
    {U : PathHistory A n → ℝ} {m M : ℝ} (hU : ∀ x, U x ∈ Set.Icc m M) :
    |(FinDist.pathLaw p n).expect U - (FinDist.pathLaw q n).expect U| ≤
      (M - m) * Real.sqrt ((∑ t ∈ Finset.range n,
        (FinDist.pathLaw p t).expect fun x ↦ (FinDist.klDiv (p t x) (q t x)).toReal) / 2) :=
  FinDist.abs_expect_pathLaw_sub_le p q n h hU

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ t < n, ∀ x ∈ (FinDist.pathLaw p t).support,
      FinDist.klDiv (p t x) (q t x) ≤ ENNReal.ofReal ε)
    {U : PathHistory A n → ℝ} {m M : ℝ} (hU : ∀ x, U x ∈ Set.Icc m M) :
    |(FinDist.pathLaw p n).expect U - (FinDist.pathLaw q n).expect U| ≤
      (M - m) * Real.sqrt (n * ε / 2) :=
  FinDist.abs_expect_pathLaw_sub_le_of_forall_klDiv_le p q n hε hstep hU

end PathPins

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
