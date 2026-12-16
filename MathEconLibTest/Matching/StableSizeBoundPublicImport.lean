/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Matching
import MathEconLibExamples.Matching.StableSizeBound

/-! # Public import for the stable contract-count bound and its marriage form -/

open MathEconLib.Matching

example {B S C : Type*} (M : Market B S C) (hsub : M.Substitutable)
    (hlad : M.SizeMonotone) {A Y : Set C} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : M.Stable A) (hY : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard :=
  M.ncard_add_ncard_inter_le_two_mul_ncard_of_stable hsub hlad hAfin hYfin hA hY

example {B S C : Type*} (M : Market B S C) (hsub : M.Substitutable)
    (hlad : M.SizeMonotone) {A Y : Set C} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : ∀ z : C, ¬ M.Blocks A {z}) (hY : M.IndRational Y) :
    (Y \ A).ncard ≤ 2 * (A \ Y).ncard :=
  M.ncard_sdiff_le_two_mul_ncard_sdiff_of_no_singleton_block hsub hlad hAfin hYfin hA hY

example {M W : Type*} [Finite M] [Finite W] (mkt : MarriageMarket M W) {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hν : mkt.IndividuallyRational ν) :
    (mkt.graphOf ν).ncard + (mkt.graphOf μ ∩ mkt.graphOf ν).ncard ≤
      2 * (mkt.graphOf μ).ncard :=
  mkt.ncard_graphOf_add_ncard_inter_le_two_mul_of_stable hμ hν

example {M W : Type*} [Finite M] [Finite W] (mkt : MarriageMarket M W) {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hν : mkt.IndividuallyRational ν) :
    (mkt.graphOf ν).ncard ≤ 2 * (mkt.graphOf μ).ncard :=
  mkt.ncard_graphOf_le_two_mul_of_stable hμ hν

/-! The bound is attained by a two-by-two marriage market. -/

open MathEconLib.Examples.Matching.StableSizeBound in
example : (market.graphOf crossed).ncard = 2 ∧ (market.graphOf couple).ncard = 1 ∧
    (market.graphOf couple ∩ market.graphOf crossed).ncard = 0 := by
  have h := size_bound_eq
  have h₁ : (market.graphOf crossed).ncard = 2 := by
    rw [graphOf_crossed, Set.ncard_pair (by decide)]
  have h₂ : (market.graphOf couple).ncard = 1 := by
    rw [graphOf_couple, Set.ncard_singleton]
  exact ⟨h₁, h₂, by omega⟩
