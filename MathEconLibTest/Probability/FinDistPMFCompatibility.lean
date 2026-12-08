/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Finite distributions and PMF composition

Public API pins, with no measurable-space assumptions, and derivations of the finite
point-mass and composition laws from Mathlib's PMF laws.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

example (μ : FinDist A) : FinDist.ofPMF μ.toPMF = μ :=
  FinDist.ofPMF_toPMF μ

example : Function.Injective (FinDist.toPMF (α := A)) :=
  FinDist.toPMF_injective

example [DecidableEq A] (a : A) : (FinDist.pure a).toPMF = PMF.pure a :=
  FinDist.toPMF_pure a

example (μ : FinDist A) (P : A → FinDist B) :
    (FinDist.finMixture μ P).toPMF = μ.toPMF.bind (fun a ↦ (P a).toPMF) :=
  FinDist.toPMF_finMixture μ P

/-- The left point-mass law follows from the corresponding Mathlib law. -/
example [DecidableEq A] (a : A) (P : A → FinDist B) :
    FinDist.finMixture (FinDist.pure a) P = P a := by
  apply FinDist.toPMF_injective
  rw [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.pure_bind]

/-- The right point-mass law follows from the corresponding Mathlib law. -/
example [DecidableEq A] (μ : FinDist A) :
    FinDist.finMixture μ FinDist.pure = μ := by
  apply FinDist.toPMF_injective
  simp only [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.bind_pure]

/-- Associativity transfers from Mathlib even for three different finite types. -/
example (μ : FinDist A) (P : A → FinDist B) (Q : B → FinDist C) :
    FinDist.finMixture (FinDist.finMixture μ P) Q =
      FinDist.finMixture μ (fun a ↦ FinDist.finMixture (P a) Q) := by
  apply FinDist.toPMF_injective
  simp only [FinDist.toPMF_finMixture, PMF.bind_bind]

/-- Positive real mass is exactly membership in Mathlib's PMF support. -/
private theorem pmf_support_iff_pos {X : Type*} [Fintype X] (d : FinDist X) (x : X) :
    x ∈ d.toPMF.support ↔ 0 < d.pmf x := by
  rw [PMF.mem_support_iff]
  change ENNReal.ofReal (d.pmf x) ≠ 0 ↔ 0 < d.pmf x
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- Bo's second client: a signal is reachable precisely from a positive-prior state
with positive conditional signal probability. No full-support assumption. -/
private theorem signal_reachable (μ : FinDist A) (P : A → FinDist B) (b : B) :
    0 < (FinDist.finMixture μ P).pmf b ↔
      ∃ a, 0 < μ.pmf a ∧ 0 < (P a).pmf b := by
  rw [← pmf_support_iff_pos, FinDist.toPMF_finMixture, PMF.mem_support_bind_iff]
  simp only [pmf_support_iff_pos]

/-- The zero-signal-mass implication needed by the finite persuasion proof (#450). -/
example (μ : FinDist A) (P : A → FinDist B) (a : A) (b : B)
    (hzero : (FinDist.finMixture μ P).pmf b = 0) :
    μ.pmf a * (P a).pmf b = 0 := by
  by_cases hμ : μ.pmf a = 0
  · simp [hμ]
  have hμpos : 0 < μ.pmf a := lt_of_le_of_ne (μ.nonneg a) (Ne.symm hμ)
  have hrow : (P a).pmf b = 0 := by
    by_contra h
    have hpos : 0 < (P a).pmf b := lt_of_le_of_ne ((P a).nonneg b) (Ne.symm h)
    have hreach := (signal_reachable μ P b).2 ⟨a, hμpos, hpos⟩
    rw [hzero] at hreach
    exact (lt_irrefl 0) hreach
  rw [hrow, mul_zero]

-- The reverse direction gives a reusable positive-probability witness for Bayes' rule.
example (μ : FinDist A) (P : A → FinDist B) (a : A) (b : B)
    (hμ : 0 < μ.pmf a) (hP : 0 < (P a).pmf b) :
    0 < (FinDist.finMixture μ P).pmf b :=
  (signal_reachable μ P b).2 ⟨a, hμ, hP⟩
