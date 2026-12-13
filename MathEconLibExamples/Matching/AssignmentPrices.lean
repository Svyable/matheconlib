/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An assignment-market welfare certificate

The Shapley–Shubik assignment game motivates a transferable surplus on each potential
pair. A price system consists of buyer utilities and seller rents. The sum of these
payoffs bounds attainable welfare when payoffs are nonnegative and cover each edge.
The gap to that bound is exact. It equals the actual welfare loss when some matching
attains the bound. No equilibrium existence theorem is assumed.
-/

@[expose] public section

namespace MathEconLib.Examples.AssignmentPrices

open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- No buyer or seller appears twice. Leaving agents unmatched is allowed. -/
def IsMatching (E : Finset (I × J)) : Prop :=
  Set.InjOn Prod.fst (E : Set (I × J)) ∧ Set.InjOn Prod.snd (E : Set (I × J))

/-- Outside options are zero. No pair can split its surplus to improve both payoffs. -/
def Covers (v : I → J → ℝ) (u : I → ℝ) (p : J → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧ ∀ i j, v i j ≤ u i + p j

/-- Total output of the matched pairs. -/
noncomputable def welfare (v : I → J → ℝ) (E : Finset (I × J)) : ℝ :=
  ∑ e ∈ E, v e.1 e.2

/-- Observable errors from priced edges and both sets of unmatched agents. -/
noncomputable def error (v : I → J → ℝ) (u : I → ℝ) (p : J → ℝ)
    (E : Finset (I × J)) : ℝ :=
  (∑ e ∈ E, (u e.1 + p e.2 - v e.1 e.2)) +
    (∑ i ∈ univ \ E.image Prod.fst, u i) + ∑ j ∈ univ \ E.image Prod.snd, p j

variable {v : I → J → ℝ} {u : I → ℝ} {p : J → ℝ} {E F : Finset (I × J)}

/-- Exact accounting, even for prices that fail the covering inequalities. -/
theorem gap_eq (h : IsMatching E) (v : I → J → ℝ) (u : I → ℝ) (p : J → ℝ) :
    (∑ i, u i) + (∑ j, p j) - welfare v E = error v u p E := by
  have hb := sum_sdiff (f := u) (subset_univ (E.image Prod.fst))
  have hs := sum_sdiff (f := p) (subset_univ (E.image Prod.snd))
  rw [sum_image h.1] at hb
  rw [sum_image h.2] at hs
  unfold welfare error
  rw [sum_sub_distrib, sum_add_distrib]
  linarith

theorem error_nonneg (h : Covers v u p) (E : Finset (I × J)) : 0 ≤ error v u p E :=
  add_nonneg (add_nonneg (sum_nonneg fun e _ ↦ sub_nonneg.mpr (h.2.2 e.1 e.2))
    (sum_nonneg fun i _ ↦ h.1 i)) (sum_nonneg fun j _ ↦ h.2.1 j)

/-- A computable bound on the gain from *any* reassignment. -/
theorem welfare_gain_le (h : Covers v u p) (he : IsMatching E) (hf : IsMatching F) :
    welfare v F - welfare v E ≤ error v u p E := by
  linarith only [gap_eq he v u p, gap_eq hf v u p, error_nonneg h F]

/-- A matching with zero error certifies the exact shortfall of every other matching. -/
theorem exact_loss (h : Covers v u p) (hf : IsMatching F) (hz : error v u p F = 0)
    (he : IsMatching E) :
    (∀ G, IsMatching G → welfare v G ≤ welfare v F) ∧
      welfare v F - welfare v E = error v u p E := by
  constructor
  · intro G hg
    linarith only [welfare_gain_le h hf hg, hz]
  · linarith only [gap_eq he v u p, gap_eq hf v u p, hz]

/-- Even with a tight matched edge, ignoring unmatched rents would certify zero loss
incorrectly. The unmatched buyer and seller can generate another five units together. -/
theorem unmatched_rents :
    let u := fun i : Bool ↦ if i then (2 : ℝ) else 1
    let p := fun j : Bool ↦ if j then (3 : ℝ) else 1
    let v := fun i j ↦ u i + p j
    let E := ({(false, false)} : Finset (Bool × Bool))
    let F := insert (true, true) E
    Covers v u p ∧ IsMatching E ∧ IsMatching F ∧ error v u p E = 5 ∧
      welfare v F - welfare v E = 5 := by
  intro u p v E F
  have he : IsMatching E := by
    simp only [IsMatching, E, coe_singleton]
    exact ⟨Set.injOn_singleton _ _, Set.injOn_singleton _ _⟩
  have hf : IsMatching F := by
    constructor <;> intro x hx y hy h <;> simp only [F, E, mem_coe, mem_insert,
      mem_singleton] at hx hy <;> rcases hx with rfl | rfl <;>
      rcases hy with rfl | rfl <;> first | rfl | contradiction
  refine ⟨?_, he, hf, ?_, ?_⟩
  · norm_num [Covers, v, u, p, Bool.forall_bool]
  · rw [← gap_eq he]
    norm_num [welfare, E, u, p, v]
  · norm_num [welfare, E, F, u, p, v]

end MathEconLib.Examples.AssignmentPrices
