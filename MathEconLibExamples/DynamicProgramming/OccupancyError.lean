/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occupancy-weighted policy residuals

For a fixed policy, use the unnormalized discounted visit counts d. The exact
identity only needs flow balance and the policy's value equation. Thus the bound
can be checked on supplied certificates without a separate convergence argument.
For uncertain transition rows the same policy is evaluated in each model, using
that model's own occupancy. A row selection lemma isolates rectangularity.
-/

@[expose] public section

namespace MathEconLib.Examples.OccupancyError

open Finset

variable {S : Type*} [Fintype S]

/-- Discounted inflow including the initial distribution. -/
def Flow (β : ℝ) (μ d : S → ℝ) (P : S → S → ℝ) : Prop :=
  ∀ j, d j = μ j + β * ∑ i, d i * P i j

/-- One-step reward plus continuation less the candidate value. -/
noncomputable def residual (β : ℝ) (r v : S → ℝ) (i : S) (row : S → ℝ) : ℝ :=
  r i + β * (∑ j, row j * v j) - v i

variable {β : ℝ} {μ d r v V e : S → ℝ} {P : S → S → ℝ}

private theorem integrate_flow (h : Flow β μ d P) (f : S → ℝ) :
    ∑ i, μ i * f i = ∑ i, d i * (f i - β * ∑ j, P i j * f j) := by
  have hi : ∀ i, μ i = d i - β * ∑ j, d j * P j i := fun i ↦ by linarith only [h i]
  simp only [hi, sub_mul, mul_sub, sum_sub_distrib, mul_assoc, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Exact initial error as the signed residual accumulated on visited states. -/
theorem error_eq (hf : Flow β μ d P) (hv : ∀ i, V i = r i + β * ∑ j, P i j * V j)
    (v : S → ℝ) :
    ∑ i, μ i * (V i - v i) = ∑ i, d i * residual β r v i (P i) := by
  rw [integrate_flow hf (fun i ↦ V i - v i)]
  refine sum_congr rfl fun i _ ↦ congrArg (d i * ·) ?_
  simp only [residual, mul_sub, sum_sub_distrib]
  linarith only [hv i]

/-- Bound the actual model with the residual envelope of its admissible rows. -/
theorem row_bound (rows : S → Set (S → ℝ)) (hp : ∀ i, P i ∈ rows i)
    (hf : Flow β μ d P) (hd : ∀ i, 0 ≤ d i)
    (hv : ∀ i, V i = r i + β * ∑ j, P i j * V j)
    (he : ∀ i, ∀ row ∈ rows i, |residual β r v i row| ≤ e i) :
    |∑ i, μ i * (V i - v i)| ≤ ∑ i, d i * e i := by
  rw [error_eq hf hv v]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hd i)]
  exact mul_le_mul_of_nonneg_left (he i _ (hp i)) (hd i)

/-- An independently selectable minimizing row at every state gives a single
model attaining all row minima. Coupled ambiguity sets may lack a simultaneous minimizer. -/
theorem rectangular_minima (rows : S → Set (S → ℝ)) (β : ℝ) (r v : S → ℝ)
    (h : ∀ i, ∃ p ∈ rows i, ∀ q ∈ rows i, residual β r v i p ≤ residual β r v i q) :
    ∃ P : S → S → ℝ, (∀ i, P i ∈ rows i) ∧
      ∀ Q : S → S → ℝ, (∀ i, Q i ∈ rows i) →
        ∀ i, residual β r v i (P i) ≤ residual β r v i (Q i) := by
  choose P hp hm using h
  exact ⟨P, hp, fun Q hQ i ↦ hm i (Q i) (hQ i)⟩

/-- With good-state probabilities θ and 1-θ, each row separately can make the
next state bad for sure. No common parameter does so. -/
theorem coupled_rows :
    (∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 ∧ θ = 0) ∧
    (∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - θ = 0) ∧
    ¬ ∃ θ : ℝ, θ = 0 ∧ 1 - θ = 0 := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, sub_self _⟩, ?_⟩
  rintro ⟨θ, rfl, h⟩
  simp at h

end MathEconLib.Examples.OccupancyError
