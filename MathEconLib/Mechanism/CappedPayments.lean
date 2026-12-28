/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity
public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith

/-!
# Fixed-allocation truthful payments under financing caps

In a finite single-agent report menu, impose a nonnegative payment domain
and arbitrary report-specific upper bounds, in addition to the native
Rochet truthful payment inequalities. Negative caps are allowed as inputs
and may certify infeasibility. Native finite LP price existence, on the
negative transpose with zero feasible price vector, yields the exact
nonnegative weighted obstruction. The result is not unrestricted Rochet
implementability and does not assert strategic equilibrium with financing.

Individual rationality, if desired, is obtained by reducing each report's
cap to its value at the truthful allocation minus its outside option.
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear.CappedPayments

open MathEconLib.Optimization.FiniteLP

variable {T O : Type*}

/-- Nonnegative report-dependent payments obeying caps and truthful reporting. -/
def Admissible (v : T → O → ℝ) (f : T → O) (cap p : T → ℝ) : Prop :=
  (∀ t, 0 ≤ p t) ∧ (∀ t, p t ≤ cap t) ∧
    ∀ t s, v t (f s) - p s ≤ v t (f t) - p t

/-- Rows encode the payment difference true report minus alternative report,
followed by a single-coordinate upper bound at each report. -/
def rows [DecidableEq T] : Matrix ((T × T) ⊕ T) T ℝ :=
  Matrix.of (Sum.elim
    (fun st j => (if st.2 = j then 1 else 0) - (if st.1 = j then 1 else 0))
    (fun t j => if t = j then 1 else 0))

/-- Right-hand sides are native Rochet misreport losses and report caps. -/
def bounds (v : T → O → ℝ) (f : T → O) (cap : T → ℝ) : (T × T) ⊕ T → ℝ :=
  Sum.elim (fun st => misreportLoss v f st.1 st.2) cap

section Finite
variable [Fintype T] [DecidableEq T]

/-- The misreport row measures the exact signed payment difference. -/
theorem row_misreport (p : T → ℝ) (s t : T) :
    (rows.mulVec p) (.inl (s, t)) = p t - p s := by
  simp [rows, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- The cap row measures the corresponding payment. -/
theorem row_cap (p : T → ℝ) (t : T) :
    (rows.mulVec p) (.inr t) = p t := by
  simp [rows, Matrix.mulVec, dotProduct, ite_mul]

/-- The native finite LP feasibility predicate is exactly capped truthfulness. -/
theorem admissible_iff_feasible (v : T → O → ℝ) (f : T → O) (cap p : T → ℝ) :
    Admissible v f cap p ↔ Feasible rows (bounds v f cap) p := by
  unfold Admissible Feasible
  rw [truthful_iff_sub_le_misreportLoss]
  constructor
  · rintro ⟨hn, hc, hic⟩
    refine ⟨hn, ?_⟩
    rintro (⟨s, t⟩ | t)
    · rw [row_misreport]
      exact hic s t
    · rw [row_cap]
      exact hc t
  · rintro ⟨hn, hrows⟩
    refine ⟨hn, fun t => ?_, fun s t => ?_⟩
    · simpa only [row_cap, bounds, Sum.elim_inr] using hrows (.inr t)
    · simpa only [row_misreport, bounds, Sum.elim_inl] using hrows (.inl (s, t))

end Finite

private theorem feasible_iff_nonnegative_bounds
    {I R : Type*} [Fintype I] [Fintype R] (A : Matrix R I ℝ) (b : R → ℝ) :
    (∃ p, Feasible A b p) ↔ ∀ w, Covers A 0 w → 0 ≤ dotProduct b w := by
  constructor
  · rintro ⟨p, hp⟩ w hw
    simpa using weak hp hw
  · intro h
    let D : Matrix I R ℝ := fun i r => -A r i
    have hd (w : R → ℝ) : Feasible D 0 w ↔ Covers A 0 w := by
      simp [Feasible, Covers, D, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        Finset.sum_neg_distrib]
    have hc (p : I → ℝ) : Covers D (-b) p ↔ Feasible A b p := by
      constructor
      · rintro ⟨hn, hcol⟩
        refine ⟨hn, fun r => ?_⟩
        have hr := hcol r
        change -b r ≤ ∑ i, (-A r i) * p i at hr
        simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hr
        exact hr
      · rintro ⟨hn, hrow⟩
        refine ⟨hn, fun r => ?_⟩
        change -b r ≤ ∑ i, (-A r i) * p i
        simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
        exact hrow r
    obtain ⟨p, hp, _⟩ := prices (c := -b) (M := 0)
      ((hd 0).2 (by simp [Covers])) (fun w hw => by
        rw [neg_dotProduct]
        exact neg_nonpos.mpr (h w ((hd w).1 hw)))
    exact ⟨p, (hc p).1 hp⟩

section Finite
variable [Fintype T] [DecidableEq T]

/-- The weighted obstruction test: every nonnegative row weight whose summed
coefficients cover zero must have a nonnegative weighted right-hand side.
This is necessary and sufficient, even if a report cap is negative. -/
theorem exists_admissible_iff_weighted (v : T → O → ℝ) (f : T → O) (cap : T → ℝ) :
    (∃ p, Admissible v f cap p) ↔
      ∀ w, Covers rows 0 w → 0 ≤ dotProduct (bounds v f cap) w := by
  rw [← feasible_iff_nonnegative_bounds]
  exact exists_congr (admissible_iff_feasible v f cap)

/-- A negative weighted right-hand side certifies that no nonnegative capped
truthful payment vector exists, and every infeasible problem has such a certificate. -/
theorem impossible_iff_obstruction (v : T → O → ℝ) (f : T → O) (cap : T → ℝ) :
    (¬ ∃ p, Admissible v f cap p) ↔
      ∃ w, Covers rows 0 w ∧ dotProduct (bounds v f cap) w < 0 := by
  rw [exists_admissible_iff_weighted]
  push Not
  rfl

omit [DecidableEq T] in
/-- Separate the obstruction's IC contribution and upper-bound contribution. -/
theorem weighted_bill (v : T → O → ℝ) (f : T → O) (cap : T → ℝ)
    (w : (T × T) ⊕ T → ℝ) :
    dotProduct (bounds v f cap) w =
      (∑ st : T × T, misreportLoss v f st.1 st.2 * w (.inl st)) +
        ∑ t, cap t * w (.inr t) := by
  simp [bounds, dotProduct, Fintype.sum_sum_type]

omit [Fintype T] [DecidableEq T] in
/-- Any capped truthful payment is also an unrestricted Rochet certificate. -/
theorem cyclicallyMonotone_of_admissible (v : T → O → ℝ) (f : T → O) (cap p : T → ℝ)
    (h : Admissible v f cap p) : CyclicallyMonotone v f :=
  (exists_payment_iff_cyclicallyMonotone v f).1 ⟨p, h.2.2⟩

end Finite

/-- Tighten the financing cap by the maximum payment consistent with IR. -/
def irCap (v : T → O → ℝ) (f : T → O) (cap outside : T → ℝ) (t : T) : ℝ :=
  min (cap t) (v t (f t) - outside t)

/-- Optional ex-post participation is exactly equivalent to tightening each
payment cap. It is not included in truthful reporting itself. -/
theorem admissible_ir_iff (v : T → O → ℝ) (f : T → O) (cap outside p : T → ℝ) :
    Admissible v f (irCap v f cap outside) p ↔
      Admissible v f cap p ∧ ∀ t, outside t ≤ v t (f t) - p t := by
  constructor
  · rintro ⟨hn, hc, hic⟩
    refine ⟨⟨hn, fun t => (hc t).trans (min_le_left _ _), hic⟩, fun t => ?_⟩
    have h := (hc t).trans (min_le_right _ _)
    linarith
  · rintro ⟨⟨hn, hc, hic⟩, hir⟩
    refine ⟨hn, fun t => le_min (hc t) ?_, hic⟩
    linarith [hir t]

/-- With individual rationality imposed, the same exact weighted test applies
to the tightened caps, even when participation is impossible at every price. -/
theorem exists_admissible_ir_iff_weighted [Fintype T] [DecidableEq T]
    (v : T → O → ℝ) (f : T → O) (cap outside : T → ℝ) :
    (∃ p, Admissible v f cap p ∧ ∀ t, outside t ≤ v t (f t) - p t) ↔
      ∀ w, Covers rows 0 w → 0 ≤ dotProduct (bounds v f (irCap v f cap outside)) w := by
  rw [← exists_admissible_iff_weighted]
  exact exists_congr (fun p => (admissible_ir_iff v f cap outside p).symm)

end MathEconLib.Mechanism.DirectMechanism.Quasilinear.CappedPayments
