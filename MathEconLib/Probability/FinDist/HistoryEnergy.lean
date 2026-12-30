/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.HistoryVariance
import Mathlib.Tactic.Linarith

/-! Held follow-up to Arthur Freitas Ramos's #2011 at 132f7676.
The history law, cumulative recursion and centered moment identity are due to that PR.
The exact energy and predictable variance statements below are candidate source,
not yet kernel checked. -/

@[expose] public section

namespace MathEconLib.Probability.FinDist.History

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional second moment averaged over the actual prefix law. -/
noncomputable def expectedVariance (k : Kernel A) (f : ∀ n, History A n → A → E)
    (t : ℕ) : ℝ :=
  (law k t).expect (fun h ↦ (k t h).expect (fun a ↦ ‖f t h a‖ ^ 2))

/-- Conditional variances collected along a realized path, before the next draw. -/
noncomputable def predictableVariance (k : Kernel A) (f : ∀ n, History A n → A → E)
    (T : ℕ) (h : History A T) : ℝ :=
  cumulative (fun n h _ ↦ (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2)) T h

/-- The one-step equality, recovered from Arthur's public centering identity. -/
theorem audit2011_energy_step (d : FinDist A) (f : A → E) (x : E)
    (hmean : d.expect f = 0) :
    d.expect (fun a ↦ ‖x + f a‖ ^ 2) =
      ‖x‖ ^ 2 + d.expect (fun a ↦ ‖f a‖ ^ 2) := by
  have h := expect_norm_sub_expect_sq d f (-x)
  simp only [hmean, sub_zero, sub_neg_eq_add, zero_add] at h
  rw [show (fun a ↦ ‖f a + x‖ ^ 2) = (fun a ↦ ‖x + f a‖ ^ 2) from
    funext fun a ↦ by rw [add_comm]] at h
  linarith

/-- Exact expected energy of any conditionally centered finite history process. -/
theorem audit2011_expect_norm_cumulative_sq_eq (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) (T : ℕ) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) =
      ∑ t ∈ Finset.range T, expectedVariance k f t := by
  induction T with
  | zero => simp [cumulative, expect_const]
  | succ n ih =>
    rw [expect_law_succ, Finset.sum_range_succ, ← ih]
    simp only [cumulative, audit2011_energy_step _ _ _ (hmean _ _)]
    exact expect_add (law k n) (fun h ↦ ‖cumulative f n h‖ ^ 2)
      (fun h ↦ (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2))

/-- The pathwise predictable variance integrates to the sum of expected variances. -/
omit [InnerProductSpace ℝ E] in
theorem audit2011_expect_predictableVariance_eq (k : Kernel A)
    (f : ∀ n, History A n → A → E) (T : ℕ) :
    (law k T).expect (predictableVariance k f T) =
      ∑ t ∈ Finset.range T, expectedVariance k f t := by
  induction T with
  | zero =>
    change (law k 0).expect (fun _ ↦ (0 : ℝ)) = 0
    exact expect_const _ _
  | succ n ih =>
    rw [expect_law_succ, Finset.sum_range_succ, ← ih]
    simp only [predictableVariance, cumulative, expect_const]
    exact expect_add (law k n)
      (fun h ↦ cumulative (fun n h _ ↦ (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2)) n h)
      (fun h ↦ (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2))

/-- Energy equals the expectation of the predictable variance accumulated along the path. -/
theorem audit2011_energy_eq_predictableVariance (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) (T : ℕ) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) =
      (law k T).expect (predictableVariance k f T) := by
  rw [audit2011_expect_norm_cumulative_sq_eq k f hmean,
    audit2011_expect_predictableVariance_eq]

/-- An adapted path budget need hold only at histories of positive mass. -/
theorem audit2011_energy_le_predictableBudget (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) (T : ℕ) {C : ℝ}
    (hbudget : ∀ h ∈ (law k T).support, predictableVariance k f T h ≤ C) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) ≤ C := by
  rw [audit2011_energy_eq_predictableVariance k f hmean, ← expect_const (law k T) C]
  exact expect_mono_of_support _ _ _ hbudget

#print axioms audit2011_energy_step
#print axioms audit2011_expect_norm_cumulative_sq_eq
#print axioms audit2011_expect_predictableVariance_eq
#print axioms audit2011_energy_eq_predictableVariance
#print axioms audit2011_energy_le_predictableBudget
end MathEconLib.Probability.FinDist.History
