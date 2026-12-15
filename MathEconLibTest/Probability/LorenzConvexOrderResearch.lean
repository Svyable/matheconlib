/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibTest.Probability.LorenzCutoffResearch
import Mathlib.Tactic.Linarith

/-!
# Bottom-mass order and lower hinges (#599)

The cutoff identity supplies the duality between bottom mass and expected
lower hinges. This fork-only client stacks on the #590 research, without
introducing another convex-order carrier. The reverse comparison is stated
at an actual cutoff; existence of cutoffs at every mass and interpolation
of an arbitrary convex test are separate remaining obligations.
-/

set_option linter.privateModule false

open BigOperators MathEconLib.Probability
open MathEconLibTest.Probability.LorenzCutoff

namespace MathEconLibTest.Probability.LorenzConvexOrder

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Bottom-mass dominance implies every expected lower-hinge inequality,
even when the underlying outcome types differ. -/
theorem hinge_le_of_bottomMass_ge
    (d : FinDist α) (e : FinDist β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, e.bottomMass g p ≤ d.bottomMass f p)
    (t : ℝ) :
    d.expect (fun a ↦ max (t - f a) 0) ≤ e.expect (fun b ↦ max (t - g b) 0) := by
  let p := d.probEvent {a | f a < t}
  have hp0 : 0 ≤ p := d.probEvent_nonneg _
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [FinDist.probEvent_eq_sum_ite, ← d.sum_one]
    exact Finset.sum_le_sum fun a _ ↦ by
      split_ifs
      · exact le_rfl
      · exact d.nonneg a
  have hlow := lower_bound e g ⟨hp0, hp1⟩ t
  have hdom := h p ⟨hp0, hp1⟩
  have heq : d.bottomMass f p = p * t - d.expect (fun a ↦ max (t - f a) 0) :=
    strict_event_eq d f t
  linarith

/-- The reverse inequality at any cutoff for the less-equal law. -/
theorem bottomMass_ge_of_hinge_le_at_cutoff
    (d : FinDist α) (e : FinDist β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ t : ℝ, d.expect (fun a ↦ max (t - f a) 0) ≤
      e.expect (fun b ↦ max (t - g b) 0))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ)
    (hl : e.probEvent {b | g b < t} ≤ p)
    (hu : p ≤ e.probEvent {b | g b ≤ t}) :
    e.bottomMass g p ≤ d.bottomMass f p := by
  rw [fractional_cutoff e g p t hl hu]
  have hlow := lower_bound d f hp t
  linarith [h t]

/-- For equal positive means, Lorenz dominance immediately gives the
lower-hinge order. No assumption of strictly positive individual incomes. -/
theorem hinge_le_of_lorenz_ge
    (d : FinDist α) (e : FinDist β) (f : α → ℝ) (g : β → ℝ)
    (hm : d.expect f = e.expect g) (hpos : 0 < e.expect g)
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, e.lorenz g p ≤ d.lorenz f p)
    (t : ℝ) :
    d.expect (fun a ↦ max (t - f a) 0) ≤ e.expect (fun b ↦ max (t - g b) 0) := by
  apply hinge_le_of_bottomMass_ge d e f g _ t
  intro p hp
  have hh := h p hp
  simp only [FinDist.lorenz, hm] at hh
  exact (div_le_div_iff_of_pos_right hpos).mp hh

/-- Finite nonnegative combinations of lower hinges preserve their order.
Affine terms cancel under the equal-mean hypothesis; arbitrary convex
interpolation on the combined finite support remains a separate theorem. -/
theorem expect_affine_hinge_sum_le {ι : Type*} [Fintype ι]
    (d : FinDist α) (e : FinDist β) (f : α → ℝ) (g : β → ℝ)
    (hm : d.expect f = e.expect g) (k m : ℝ)
    (c t : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x : ℝ, d.expect (fun a ↦ max (x - f a) 0) ≤
      e.expect (fun b ↦ max (x - g b) 0)) :
    k + m * d.expect f + (∑ i, c i * d.expect (fun a ↦ max (t i - f a) 0)) ≤
    k + m * e.expect g + (∑ i, c i * e.expect (fun b ↦ max (t i - g b) 0)) := by
  rw [hm]
  exact add_le_add_left (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (h (t i)) (hc i)) _

end MathEconLibTest.Probability.LorenzConvexOrder
