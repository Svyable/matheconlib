/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.CappedPayments
import Mathlib.Tactic.NormNum

/-!
# A tight financing cap

A low type values the good at two and a high type at three. Allocation only
to the high type is implementable with nonnegative payments in the absence
of caps, but with both payments bounded by C the exact cutoff is C ≥ 2.
A two-row certificate demonstrates the obstruction below two.
-/

@[expose] public section

namespace MathEconLibExamples.CappedPayments

open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.Mechanism.DirectMechanism.Quasilinear.CappedPayments
open MathEconLib.Optimization.FiniteLP

/-- Value of the allocated good, for low and high type respectively. -/
def value (t o : Bool) : ℝ := if o then (if t then 3 else 2) else 0

/-- The high type receives the good and pays two; the low type pays zero. -/
def pay (t : Bool) : ℝ := if t then 2 else 0

/-- The exact cap frontier, including feasibility at equality. -/
theorem cap_iff (C : ℝ) :
    (∃ p, Admissible value id (fun _ => C) p) ↔ 2 ≤ C := by
  constructor
  · rintro ⟨p, hp⟩
    have h := hp.2.2 false true
    have h₀ := hp.1 false
    have hc := hp.2.1 true
    norm_num [value] at h
    linarith
  · intro h
    refine ⟨pay, ?_, ?_, ?_⟩
    · intro t
      cases t <;> norm_num [pay]
    · intro t
      cases t <;> norm_num [pay] <;> linarith
    · intro t s
      cases t <;> cases s <;> norm_num [pay, value]

/-- Native unbounded Rochet's certificate is satisfied although small caps fail. -/
theorem unrestricted_cycles : CyclicallyMonotone value id :=
  (exists_payment_iff_cyclicallyMonotone value id).1
    ⟨pay, by norm_num [pay, value, Bool.forall_bool]⟩

/-- Weight one on the low type's high-report comparison and the high cap;
all other rows get weight zero. -/
def witness (r : (Bool × Bool) ⊕ Bool) : ℝ :=
  if r = .inl (true, false) ∨ r = .inr true then 1 else 0

/-- The two rows together have nonnegative coefficients on every payment. -/
theorem witness_covers : Covers rows 0 witness := by
  constructor
  · rintro (⟨s, t⟩ | t)
    · cases s <;> cases t <;> norm_num [witness]
    · cases t <;> norm_num [witness]
  · intro t
    cases t <;>
      norm_num [rows, witness, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Bool.forall_bool]

/-- The signed bill of the obstruction is C minus two exactly. -/
theorem witness_bill (C : ℝ) :
    dotProduct (bounds value id (fun _ => C)) witness = C - 2 := by
  rw [weighted_bill]
  norm_num [value, witness, misreportLoss, Fintype.sum_prod_type]
  ring

/-- Any smaller cap has an explicit native Farkas/LP obstruction. -/
theorem witness_obstruction (C : ℝ) (h : C < 2) :
    Covers rows 0 witness ∧ dotProduct (bounds value id (fun _ => C)) witness < 0 :=
  ⟨witness_covers, by rw [witness_bill]; linarith⟩

/-- A cap of two is attained and is consistent with zero outside utility. -/
theorem cap_two_and_ir :
    Admissible value id (fun _ => 2) pay ∧ ∀ t, 0 ≤ value t (id t) - pay t := by
  norm_num [Admissible, value, pay, Bool.forall_bool]

end MathEconLibExamples.CappedPayments
