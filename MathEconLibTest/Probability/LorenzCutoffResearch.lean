/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional cutoff research for #590

Fork-only client of Michel Hua's #595, pinned at ee1bbdbd. Use the
attained partial-weight minimum, the separating-event equality and the
existing quantile increment bound. No second Lorenz or Gini definition.
-/

@[expose] public section

set_option linter.privateModule false

open BigOperators MathEconLib.Probability

namespace MathEconLibTest.Probability.LorenzCutoff

variable {α : Type*} [Fintype α]

/-- The expected lower hinge gives a dual lower bound at every valid mass. -/
theorem lower_bound (d : FinDist α) (f : α → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    p * t - d.expect (fun a ↦ max (t - f a) 0) ≤ d.bottomMass f p := by
  obtain ⟨w, hw, hB⟩ := d.exists_mem_partialWeights_bottomMass_eq f hp
  obtain ⟨hw0, hwd, hws⟩ := FinDist.mem_partialWeights.1 hw
  have hpt : ∑ a, w a * t = p * t := by rw [← Finset.sum_mul, hws]
  have key (a : α) : w a * t ≤ w a * f a + d.pmf a * max (t - f a) 0 := by
    by_cases h : f a ≤ t
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have hm := mul_le_mul_of_nonneg_right (hwd a) (sub_nonneg.mpr h)
      nlinarith only [hm]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw0 a)
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) ↦ key a)
  rw [Finset.sum_add_distrib, hpt, ← hB] at hsum
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  linarith

private theorem event_mass_le_one (d : FinDist α) (s : Set α) [DecidablePred (· ∈ s)] :
    d.probEvent s ≤ 1 := by
  rw [FinDist.probEvent_eq_sum_ite, ← d.sum_one]
  exact Finset.sum_le_sum fun a _ ↦ by
    split_ifs
    · exact le_rfl
    · exact d.nonneg a

/-- At the strict lower event the dual bound is attained. -/
theorem strict_event_eq (d : FinDist α) (f : α → ℝ) (t : ℝ) :
    d.bottomMass f (d.probEvent {a | f a < t}) =
      d.probEvent {a | f a < t} * t - d.expect (fun a ↦ max (t - f a) 0) := by
  rw [d.bottomMass_probEvent_eq f (s := {a | f a < t}) (t := t)
    (fun a ha ↦ le_of_lt ha) (fun a ha ↦ le_of_not_gt ha)]
  rw [FinDist.probEvent_eq_sum_ite, FinDist.expect_eq_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a < t
  · simp only [Set.mem_setOf_eq, if_pos h, smul_eq_mul, max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · simp only [Set.mem_setOf_eq, if_neg h, smul_eq_mul,
      max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), zero_mul, mul_zero, sub_zero]

/-- Fractional cutoff identity, including ties and signed observables.
The lower bound is universal; the upper bound fills mass at price at most t. -/
theorem fractional_cutoff (d : FinDist α) (f : α → ℝ) (p t : ℝ)
    (hl : d.probEvent {a | f a < t} ≤ p)
    (hu : p ≤ d.probEvent {a | f a ≤ t}) :
    d.bottomMass f p = p * t - d.expect (fun a ↦ max (t - f a) 0) := by
  have h0 := d.probEvent_nonneg {a | f a < t}
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨h0.trans hl, hu.trans (event_mass_le_one d {a | f a ≤ t})⟩
  have hupper := d.bottomMass_le_add f h0 hl hu
  rw [strict_event_eq d f t] at hupper
  refine le_antisymm ?_ (lower_bound d f hp t)
  linarith

end MathEconLibTest.Probability.LorenzCutoff
