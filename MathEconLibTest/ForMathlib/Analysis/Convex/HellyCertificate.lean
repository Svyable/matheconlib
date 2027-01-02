/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification.HellyBoxCertificate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness controls for scalar Helly bounds

The full d-dimensional coordinate box has 2d halfspaces. With the sum as
scalar target, every upper-coordinate bound is needed to certify the
upper endpoint and every lower-coordinate bound for the lower endpoint.
-/

@[expose] public section

namespace MathEconLibTest.ConvexCertificate

open scoped BigOperators
open Finset

/-- False is a lower coordinate bound, true an upper coordinate bound. -/
def CubeHolds {d : ℕ} (t : Finset (Fin d × Bool)) (x : Fin d → ℝ) : Prop :=
  ∀ p ∈ t, if p.2 then x p.1 ≤ 1 else 0 ≤ x p.1

theorem full_box_endpoints (d : ℕ) :
    CubeHolds (univ : Finset (Fin d × Bool)) (fun _ => 0) ∧
      CubeHolds (univ : Finset (Fin d × Bool)) (fun _ => 1) ∧
      ∀ x, CubeHolds (univ : Finset (Fin d × Bool)) x →
        0 ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ (d : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ _
    cases b <;> norm_num
  · rintro ⟨i, b⟩ _
    cases b <;> norm_num
  · intro x hx
    have hlo (i : Fin d) : 0 ≤ x i := hx (i, false) (mem_univ _)
    have hhi (i : Fin d) : x i ≤ 1 := hx (i, true) (mem_univ _)
    refine ⟨sum_nonneg (fun i _ => hlo i), ?_⟩
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := sum_le_sum fun i _ => hhi i
      _ = _ := by simp

/-- Omitting any upper bound allows this explicit larger-sum witness. -/
theorem upper_requires_each {d : ℕ} (t : Finset (Fin d × Bool))
    (h : ∀ x, CubeHolds t x → (∑ i, x i) ≤ (d : ℝ)) (i : Fin d) :
    (i, true) ∈ t := by
  by_contra hn
  let x : Fin d → ℝ := fun j => if j = i then 2 else 1
  have hx : CubeHolds t x := by
    rintro ⟨j, b⟩ hj
    cases b
    · change 0 ≤ x j
      by_cases he : j = i <;> norm_num [x, he]
    · change x j ≤ 1
      have he : j ≠ i := by
        intro he
        subst j
        exact hn hj
      simp [x, he]
  have he : x = fun j => 1 + if j = i then (1 : ℝ) else 0 := by
    funext j
    by_cases he : j = i <;> norm_num [x, he]
  have hsum : (∑ j, x j) = (d : ℝ) + 1 := by
    rw [he, sum_add_distrib]
    simp
  have hb := h x hx
  linarith only [hsum, hb]

/-- Omitting any lower bound allows this explicit negative-sum witness. -/
theorem lower_requires_each {d : ℕ} (t : Finset (Fin d × Bool))
    (h : ∀ x, CubeHolds t x → 0 ≤ (∑ i, x i)) (i : Fin d) :
    (i, false) ∈ t := by
  by_contra hn
  let x : Fin d → ℝ := fun j => if j = i then -1 else 0
  have hx : CubeHolds t x := by
    rintro ⟨j, b⟩ hj
    cases b
    · change 0 ≤ x j
      have he : j ≠ i := by
        intro he
        subst j
        exact hn hj
      simp [x, he]
    · change x j ≤ 1
      by_cases he : j = i <;> norm_num [x, he]
  have hsum : (∑ j, x j) = -1 := by simp [x]
  have hb := h x hx
  linarith only [hsum, hb]

/-- Both bounds together require all 2d coordinates of the constraint
index (also valid when d=0). -/
theorem both_require_full {d : ℕ} (t : Finset (Fin d × Bool))
    (hl : ∀ x, CubeHolds t x → 0 ≤ (∑ i, x i))
    (hu : ∀ x, CubeHolds t x → (∑ i, x i) ≤ (d : ℝ)) :
    t.card = 2 * d := by
  have he : t = univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨i, b⟩
    cases b
    · exact lower_requires_each t hl i
    · exact upper_requires_each t hu i
  rw [he]
  simp [Nat.mul_comm]

end MathEconLibTest.ConvexCertificate
