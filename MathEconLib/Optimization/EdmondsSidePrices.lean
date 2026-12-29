/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Edmonds
public import MathEconLib.Optimization.FiniteLP
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Side-resource prices for a finite submodular base

The allocation remains in the native full-allocation Edmonds base, is
nonnegative, and must satisfy additional arbitrary linear capacity rows.
An optimal bill is obtained by charging only the additional rows and
calling the native greedy support function at adjusted signed returns.
The existence of such side prices follows from finite mixed LP strong
duality (and hence Toda's Farkas theorem), not from an assumption of strict
feasibility. This is an exact pricing certificate, not a polynomial-time
algorithm for finding those prices.

The dependencies are the actual held MEL #1606 and #1361/#881. No separate
submodular or LP representation is introduced. Classical LP/Lagrangian
duality and Edmonds (1970), Submodular functions, matroids, and certain
polyhedra; no novelty claim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset MathEconLib.Preferences
open scoped BigOperators

namespace MathEconLib.Optimization.Edmonds

variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]

/-- The additional constraints do not change the native submodular base. -/
def sideFeasible (f : Finset V → ℝ) (A : Matrix R V ℝ) (b : R → ℝ)
    (x : V → ℝ) : Prop :=
  x ∈ base f ∧ (∀ i, 0 ≤ x i) ∧ ∀ r, (A.mulVec x) r ≤ b r

/-- Returns remaining after paying the proposed side-resource prices. -/
def adjusted (w : V → ℝ) (A : Matrix R V ℝ) (p : R → ℝ) : V → ℝ :=
  fun i => w i - (A.transpose.mulVec p) i

/-- A bill for the relaxed greedy problem plus the purchased capacity. -/
def sideBill (f : Finset V → ℝ) (w : V → ℝ) (A : Matrix R V ℝ)
    (b p : R → ℝ) : ℝ :=
  support f (order (adjusted w A p)) (adjusted w A p) + dotProduct b p

omit [DecidableEq V] in
private theorem adjusted_value (w : V → ℝ) (A : Matrix R V ℝ) (p : R → ℝ)
    (x : V → ℝ) :
    value (adjusted w A p) x = value w x - dotProduct (A.mulVec x) p := by
  simp only [value, adjusted, sub_mul, sum_sub_distrib]
  change dotProduct w x - dotProduct (A.transpose.mulVec p) x =
    dotProduct w x - dotProduct (A.mulVec x) p
  rw [FiniteLP.accounting]

/-- Every nonnegative side-price vector gives an upper bound on any
feasible objective, even when the adjusted returns are negative. -/
theorem value_le_sideBill (f : Finset V → ℝ) (w : V → ℝ) (A : Matrix R V ℝ)
    (b p : R → ℝ) (x : V → ℝ)
    (h0 : f ∅ = 0) (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (hx : sideFeasible f A b x) (hp : ∀ r, 0 ≤ p r) :
    value w x ≤ sideBill f w A b p := by
  let c := adjusted w A p
  obtain ⟨hg, he⟩ := optimal f (order c) c h0 hs (sorted c)
  have hv : value c x ≤ support f (order c) c :=
    (((Choice.mem_maximizers_ofUtility _).mp hg).2 hx.1).trans_eq he
  have hb : dotProduct (A.mulVec x) p ≤ dotProduct b p :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hx.2.2 r) (hp r)
  change value (adjusted w A p) x ≤ _ at hv
  rw [adjusted_value] at hv
  unfold sideBill
  change _ ≤ support f (order c) c + _
  linarith

/-- Each native set inequality is one finite LP capacity row. -/
private def coalitionMatrix (V : Type*) [DecidableEq V] : Matrix (Finset V) V ℝ :=
  fun S i => if i ∈ S then 1 else 0

private def allMatrix (A : Matrix R V ℝ) : Matrix (Finset V ⊕ R) V ℝ :=
  Sum.elim (coalitionMatrix V) A

private def allBounds (f : Finset V → ℝ) (b : R → ℝ) : Finset V ⊕ R → ℝ :=
  Sum.elim f b

private def fullRow (V : Type*) : Matrix Unit V ℝ := fun _ _ => 1

private theorem coalition_row (S : Finset V) (x : V → ℝ) :
    ((coalitionMatrix V).mulVec x) S = ∑ i ∈ S, x i := by
  change (∑ i, (if i ∈ S then (1 : ℝ) else 0) * x i) = _
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  ext i
  simp

omit [Fintype R] in
private theorem sideFeasible_iff_lp (f : Finset V → ℝ) (A : Matrix R V ℝ)
    (b : R → ℝ) (x : V → ℝ) :
    sideFeasible f A b x ↔
      FiniteLP.Balanced (allMatrix A) (allBounds f b) (fullRow V) (fun _ => f univ) x := by
  have he : ((fullRow V).mulVec x) () = ∑ i, x i := by
    simp [fullRow, Matrix.mulVec, dotProduct]
  constructor
  · intro h
    refine ⟨⟨h.2.1, ?_⟩, ?_⟩
    · intro r
      cases r with
      | inl S =>
        change ((coalitionMatrix V).mulVec x) S ≤ f S
        rw [coalition_row]
        exact h.1.1 S
      | inr r => exact h.2.2 r
    · intro j
      cases j
      rw [he]
      exact h.1.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h.1.1, ?_⟩
    · intro S
      rw [← coalition_row]
      exact h.1.2 (.inl S)
    · rw [← he]
      exact h.2 ()
    · intro r
      exact h.1.2 (.inr r)

/-- With normalization, monotonicity and submodularity, any nonempty
side-constrained base has an attaining allocation and side price vector.
These prices compress the full coalition-row LP dual into one call to the
native greedy support function at adjusted returns. -/
theorem exists_exact_sideBill (f : Finset V → ℝ) (w : V → ℝ)
    (A : Matrix R V ℝ) (b : R → ℝ)
    (h0 : f ∅ = 0) (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (hm : Monotone f) (hx : ∃ x, sideFeasible f A b x) :
    ∃ x p, sideFeasible f A b x ∧ (∀ r, 0 ≤ p r) ∧ value w x = sideBill f w A b p := by
  obtain ⟨x0, hx0⟩ := hx
  have hbase := (Choice.mem_maximizers_ofUtility _).mp
    (optimal f (order w) w h0 hs (sorted w)).1
  obtain ⟨x, u, q, hxf, hu, he⟩ := FiniteLP.strong_mixed (c := w)
    ((sideFeasible_iff_lp f A b x0).mp hx0) ⟨value w (greedy f (order w)),
      fun y hy => hbase.2 ((sideFeasible_iff_lp f A b y).mpr hy).1⟩
  let p : R → ℝ := fun r => u (.inr r)
  let ell : Finset V → ℝ := fun S => u (.inl S)
  let c := adjusted w A p
  have hx : sideFeasible f A b x := (sideFeasible_iff_lp f A b x).mpr hxf
  have hp : ∀ r, 0 ≤ p r := fun r => hu.1 (.inr r)
  have hcol : FiniteLP.Supports (coalitionMatrix V) (fullRow V) c ell q := by
    refine ⟨fun S => hu.1 (.inl S), ?_⟩
    intro i
    have hc := hu.2 i
    change w i ≤ (∑ r, allMatrix A r i * u r) + ((fullRow V).transpose.mulVec q) i at hc
    rw [Fintype.sum_sum_type] at hc
    change w i ≤ ((coalitionMatrix V).transpose.mulVec ell) i +
      (A.transpose.mulVec p) i + ((fullRow V).transpose.mulVec q) i at hc
    change w i - (A.transpose.mulVec p) i ≤
      ((coalitionMatrix V).transpose.mulVec ell) i + ((fullRow V).transpose.mulVec q) i
    linarith
  let B := dotProduct f ell + dotProduct (fun _ : Unit => f univ) q
  have hB : value w x = B + dotProduct b p := by
    change dotProduct w x = dotProduct (allBounds f b) u +
      dotProduct (fun _ : Unit => f univ) q at he
    have hr : dotProduct (allBounds f b) u = dotProduct f ell + dotProduct b p := by
      unfold dotProduct
      rw [Fintype.sum_sum_type]
      rfl
    rw [hr] at he
    change dotProduct w x = _
    dsimp only [B]
    linarith
  let g := greedy f (order c)
  have hg := greedy_mem f (order c) h0 hs
  have hgf : FiniteLP.Balanced (coalitionMatrix V) f (fullRow V)
      (fun _ : Unit => f univ) g := by
    refine ⟨⟨greedy_nonneg f (order c) hm, fun S => ?_⟩, ?_⟩
    · rw [coalition_row]
      exact hg.1 S
    · intro j
      change (∑ i, (1 : ℝ) * g i) = f univ
      simp only [one_mul]
      exact hg.2
  have hgB : value c g ≤ B := FiniteLP.weak_mixed hgf hcol
  have hsupport : value c g = support f (order c) c :=
    (optimal f (order c) c h0 hs (sorted c)).2
  have hupper : value w x ≤ sideBill f w A b p :=
    value_le_sideBill f w A b p x h0 hs hx hp
  refine ⟨x, p, hx, hp, le_antisymm hupper ?_⟩
  unfold sideBill
  change support f (order c) c + dotProduct b p ≤ value w x
  rw [← hsupport, hB]
  linarith

/-- The exact bill is minimal among all nonnegative side-price bills,
and the returned allocation maximizes the original constrained objective. -/
theorem side_price_certificate (f : Finset V → ℝ) (w : V → ℝ)
    (A : Matrix R V ℝ) (b : R → ℝ)
    (h0 : f ∅ = 0) (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (hm : Monotone f) (hx : ∃ x, sideFeasible f A b x) :
    ∃ x p, sideFeasible f A b x ∧ (∀ r, 0 ≤ p r) ∧
      value w x = sideBill f w A b p ∧
      (∀ y, sideFeasible f A b y → value w y ≤ value w x) ∧
      (∀ q, (∀ r, 0 ≤ q r) → sideBill f w A b p ≤ sideBill f w A b q) := by
  obtain ⟨x, p, hxf, hp, he⟩ := exists_exact_sideBill f w A b h0 hs hm hx
  refine ⟨x, p, hxf, hp, he, ?_, ?_⟩
  · intro y hy
    rw [he]
    exact value_le_sideBill f w A b p y h0 hs hy hp
  · intro q hq
    rw [← he]
    exact value_le_sideBill f w A b q x h0 hs hxf hq

end MathEconLib.Optimization.Edmonds
