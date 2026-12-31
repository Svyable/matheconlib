/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.MixedFeasibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Welfare targets under shared resource capacities

A finite lottery over divisible menu allocations is feasible when its resource
use respects every cap and its expected group utility meets every target.
The dual separates unattainable group targets, not merely aggregate welfare.
The native mixed feasibility alternative supplies the certificate; there is
no separate probability, welfare preference or optimization carrier.

This is finite linear separation, with no strict-feasibility or initial
feasible-plan assumption. A failed fixed target is not a claim of Pareto
efficiency: all nonnegative gain vectors with at least one strict coordinate
must be ruled out for that purpose. See also the ordinal Welfare.Pareto API.
-/

@[expose] public noncomputable section

open BigOperators Matrix MathEconLib.Optimization.FiniteLP

namespace MathEconLibExamples.WelfareTargets

variable {I R G : Type*} [Fintype I] [Fintype R] [Fintype G]

/-- Resource rows followed by negated utility rows, so both are upper bounds. -/
def rows (A : Matrix R I ℝ) (U : Matrix G I ℝ) : Matrix (R ⊕ G) I ℝ :=
  Sum.elim A (fun g i => -U g i)

/-- The upper bound for a negated utility row is the negative target. -/
def bounds (b : R → ℝ) (z : G → ℝ) : R ⊕ G → ℝ :=
  Sum.elim b (fun g => -z g)

/-- The only exact balance is unit mass. -/
def massRow : Matrix Unit I ℝ := fun _ _ => 1

/-- A unit-mass allocation satisfies all resource caps and group targets. -/
def Meets (A : Matrix R I ℝ) (b : R → ℝ) (U : Matrix G I ℝ)
    (z : G → ℝ) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ r, (A.mulVec w) r ≤ b r) ∧ ∀ g, z g ≤ (U.mulVec w) g

omit [Fintype R] [Fintype G] in
/-- Native LP encoding of each group no-harm or gain bound. -/
theorem meets_iff_balanced (A : Matrix R I ℝ) (b : R → ℝ)
    (U : Matrix G I ℝ) (z : G → ℝ) (w : I → ℝ) :
    Meets A b U z w ↔ Balanced (rows A U) (bounds b z) massRow 1 w := by
  constructor
  · rintro ⟨hn,hm,hr,hg⟩
    refine ⟨⟨hn,?_⟩,?_⟩
    · rintro (r | g)
      · exact hr r
      · change (∑ i, (-U g i) * w i) ≤ -z g
        have h : z g ≤ ∑ i, U g i * w i := hg g
        simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using h
    · intro j
      simpa [massRow,Matrix.mulVec,dotProduct] using hm
  · rintro ⟨⟨hn,hr⟩,hm⟩
    refine ⟨hn,?_,fun r => hr (.inl r),fun g => ?_⟩
    · simpa [massRow,Matrix.mulVec,dotProduct] using hm ()
    · have h : (∑ i, (-U g i) * w i) ≤ -z g := hr (.inr g)
      change z g ≤ ∑ i, U g i * w i
      simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using h

/-- The two nonnegative price families have opposite roles in the bill.
The scalar unit-mass multiplier is unrestricted in sign. -/
def bill (b : R → ℝ) (z : G → ℝ) (p : R → ℝ) (l : G → ℝ) (t : ℝ) : ℝ :=
  dotProduct b p - dotProduct z l + t

/-- Every action's weighted group benefit is covered by its resource bill
plus the scalar mass multiplier. -/
def ColumnCovers (A : Matrix R I ℝ) (U : Matrix G I ℝ)
    (p : R → ℝ) (l : G → ℝ) (t : ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ (∀ g, 0 ≤ l g) ∧
    ∀ i, dotProduct (U.transpose i) l ≤ dotProduct (A.transpose i) p + t

omit [Fintype I] in
theorem covers_iff_supports (A : Matrix R I ℝ) (U : Matrix G I ℝ)
    (p : R → ℝ) (l : G → ℝ) (t : ℝ) :
    ColumnCovers A U p l t ↔
      Supports (rows A U) massRow 0 (Sum.elim p l) (fun _ => t) := by
  constructor
  · rintro ⟨hp,hl,hc⟩
    refine ⟨?_,fun i => ?_⟩
    · rintro (r | g)
      · exact hp r
      · exact hl g
    · change 0 ≤ (∑ r : R ⊕ G, rows A U r i * Sum.elim p l r) +
        ∑ j : Unit, massRow j i * t
      rw [Fintype.sum_sum_type]
      change 0 ≤ ((∑ r, A r i * p r) + ∑ g, (-U g i) * l g) +
        ∑ j : Unit, (1 : ℝ) * t
      simp only [one_mul,Fintype.sum_unique,neg_mul,Finset.sum_neg_distrib]
      have h := hc i
      change (∑ g, U g i * l g) ≤ (∑ r, A r i * p r) + t at h
      linarith
  · rintro ⟨hp,hc⟩
    refine ⟨fun r => hp (.inl r),fun g => hp (.inr g),fun i => ?_⟩
    have h := hc i
    change 0 ≤ (∑ r : R ⊕ G, rows A U r i * Sum.elim p l r) +
      ∑ j : Unit, massRow j i * t at h
    rw [Fintype.sum_sum_type] at h
    change 0 ≤ ((∑ r, A r i * p r) + ∑ g, (-U g i) * l g) +
      ∑ j : Unit, (1 : ℝ) * t at h
    simp only [one_mul,Fintype.sum_unique,neg_mul,Finset.sum_neg_distrib] at h
    change (∑ g, U g i * l g) ≤ (∑ r, A r i * p r) + t
    linarith

theorem native_bill (b : R → ℝ) (z : G → ℝ) (p : R → ℝ) (l : G → ℝ) (t : ℝ) :
    dotProduct (bounds b z) (Sum.elim p l) + dotProduct (1 : Unit → ℝ) (fun _ => t) =
      bill b z p l t := by
  change (∑ r : R ⊕ G, bounds b z r * Sum.elim p l r) +
    (∑ j : Unit, (1 : ℝ) * t) = bill b z p l t
  rw [Fintype.sum_sum_type]
  simp only [bounds,Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib,
    one_mul,Fintype.sum_unique,bill,dotProduct]
  ring

/-- Exact feasibility: all supporting group/resource bills must be nonnegative. -/
theorem exists_meets_iff_prices (A : Matrix R I ℝ) (b : R → ℝ)
    (U : Matrix G I ℝ) (z : G → ℝ) :
    (∃ w, Meets A b U z w) ↔
      ∀ p l t, ColumnCovers A U p l t → 0 ≤ bill b z p l t := by
  have he : (∃ w, Meets A b U z w) ↔
      ∃ w, Balanced (rows A U) (bounds b z) massRow 1 w :=
    exists_congr (meets_iff_balanced A b U z)
  rw [he,balanced_iff_nonneg_bill]
  constructor
  · intro h p l t hc
    rw [← native_bill b z p l t]
    exact h _ _ ((covers_iff_supports A U p l t).mp hc)
  · intro h v q hs
    let p : R → ℝ := fun r => v (.inl r)
    let l : G → ℝ := fun g => v (.inr g)
    have hv : Sum.elim p l = v := by
      funext r
      cases r <;> rfl
    have hq : (fun _ : Unit => q ()) = q := by
      funext j
      cases j
      rfl
    have hc := (covers_iff_supports A U p l (q ())).mpr
      (by simpa only [hv,hq] using hs)
    have hb := h p l (q ()) hc
    rw [← native_bill b z p l (q ()),hv,hq] at hb
    exact hb

/-- A strictly negative bill is an exact separating certificate. -/
theorem not_exists_meets_iff_separation (A : Matrix R I ℝ) (b : R → ℝ)
    (U : Matrix G I ℝ) (z : G → ℝ) :
    (¬ ∃ w, Meets A b U z w) ↔
      ∃ p l t, ColumnCovers A U p l t ∧ bill b z p l t < 0 := by
  rw [exists_meets_iff_prices]
  push Not
  rfl

omit [Fintype R] [Fintype G] in
/-- Ruling out all nonnegative gain targets having a positive coordinate is
equivalent to ruling out every feasible coordinatewise Pareto improvement.
This statement uses numerical utilities, not a new ordinal preference API. -/
theorem exists_gain_iff (A : Matrix R I ℝ) (b : R → ℝ)
    (U : Matrix G I ℝ) (z : G → ℝ) :
    (∃ d : G → ℝ, (∀ g, 0 ≤ d g) ∧ (∃ g, 0 < d g) ∧
      ∃ w, Meets A b U (fun g => z g + d g) w) ↔
      ∃ w, Meets A b U z w ∧ ∃ g, z g < (U.mulVec w) g := by
  constructor
  · rintro ⟨d,hd,⟨g,hg⟩,w,hn,hm,hr,hu⟩
    refine ⟨w,⟨hn,hm,hr,fun j => ?_⟩,g,?_⟩
    · linarith [hu j,hd j]
    · linarith [hu g]
  · rintro ⟨w,h,⟨g,hg⟩⟩
    refine ⟨fun j => (U.mulVec w) j - z j,fun j => sub_nonneg.mpr (h.2.2.2 j),
      ⟨g,sub_pos.mpr hg⟩,w,h.1,h.2.1,h.2.2.1,fun j => ?_⟩
    linarith

end MathEconLibExamples.WelfareTargets
