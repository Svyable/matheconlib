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

/-!
# Interim allocation cuts under correlated types

A profile ω determines each bidder's type. The mass function p is the actual
joint law. Each bidder chooses a set of types for the cut. The sum of their
interim allocation masses is bounded by the probability that at least one
chosen type occurs. The companion exact flow solver constructs an allocation
or a violated cut.
-/

@[expose] public section

namespace MathEconLib.Examples.InterimCuts

open Finset

variable {Ω I T : Type*} [Fintype Ω] [Fintype I] [DecidableEq T]

/-- Interim probabilities are conditional expectations on each bidder's own type.
Writing them in mass form also covers zero-probability types. -/
def Implements (p : Ω → ℝ) (typeOf : Ω → I → T) (x : I → T → ℝ) (a : Ω → I → ℝ) : Prop :=
  (∀ ω i, 0 ≤ a ω i) ∧ (∀ ω, ∑ i, a ω i ≤ 1) ∧
    ∀ i t, (∑ ω, if typeOf ω i = t then p ω * a ω i else 0) =
      (∑ ω, if typeOf ω i = t then p ω else 0) * x i t

/-- Demand is the sum of the requested allocation masses on the chosen types. -/
noncomputable def demand (p : Ω → ℝ) (typeOf : Ω → I → T) (x : I → T → ℝ)
    (U : I → Finset T) : ℝ :=
  ∑ i, ∑ t ∈ U i, (∑ ω, if typeOf ω i = t then p ω else 0) * x i t

/-- Profile capacity counts profiles with several selected bidders only once. -/
noncomputable def capacity (p : Ω → ℝ) (typeOf : Ω → I → T) (U : I → Finset T) : ℝ :=
  ∑ ω, if ∃ i, typeOf ω i ∈ U i then p ω else 0

theorem cut_le {p : Ω → ℝ} {typeOf : Ω → I → T} {x : I → T → ℝ} {a : Ω → I → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (ha : Implements p typeOf x a) (U : I → Finset T) :
    demand p typeOf x U ≤ capacity p typeOf U := by
  have he (i : I) :
      (∑ t ∈ U i, (∑ ω, if typeOf ω i = t then p ω else 0) * x i t) =
      ∑ ω, if typeOf ω i ∈ U i then p ω * a ω i else 0 := by
    simp_rw [← ha.2.2 i]
    rw [sum_comm]
    exact sum_congr rfl fun ω _ ↦ by simp
  unfold demand capacity
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun ω _ ↦ ?_
  split
  next =>
    have h := mul_le_mul_of_nonneg_left (ha.2.1 ω) (hp ω)
    rw [mul_sum, mul_one] at h
    refine le_trans (sum_le_sum fun i _ ↦ ?_) h
    split
    · exact le_rfl
    · exact mul_nonneg (hp ω) (ha.1 ω i)
  next h =>
    exact le_of_eq (sum_eq_zero fun i _ ↦ ite_eq_right (fun hi ↦ h ⟨i, hi⟩))

theorem impossible_of_violated_cut {p : Ω → ℝ} {typeOf : Ω → I → T} {x : I → T → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (U : I → Finset T)
    (h : capacity p typeOf U < demand p typeOf x U) :
    ¬ ∃ a, Implements p typeOf x a := by
  rintro ⟨a, ha⟩
  exact h.not_ge (cut_le hp ha U)

end MathEconLib.Examples.InterimCuts
