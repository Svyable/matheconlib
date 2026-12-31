/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Integer procurement budgets by residue classes

Inspired by the anonymous Apache-2.0 GL(n) release,
`ForMathlib/Combinatorics/WeightedSimplex.lean` at
9924a353b78b2920c20fdf585ae0e302d6206451
(`Finsupp.ncard_weight_le_mul_le`). The independent native derivation
extends its count bound to an exact feasible-plan partition and a consumer
in the existing constrained-program API.

Quantities and unit costs are natural numbers. Positive unit costs ensure
finiteness; division into residue classes itself does not require them.
The decomposition preserves arbitrary objectives evaluated on reconstructed
bundles, not just linear objectives. It makes no runtime claim.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Optimization.IntegerBudgetResidues

open Finset Finsupp
open MathEconLib.Optimization
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Feasible nonnegative integer bundles at the stated integer budget. -/
abbrev BudgetBundle (w : I → ℕ) (B : ℕ) :=
  {x : I →₀ ℕ // Finsupp.weight w x ≤ B}

/-- Quotient of every coordinate of a bundle by the same positive radix. -/
def quotient (e : ℕ) [NeZero e] (x : I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ((Nat.divModEquiv e) (x i)).1)

/-- Residues of every coordinate, with no loss of information. -/
def residue (e : ℕ) [NeZero e] (x : I →₀ ℕ) : I → Fin e :=
  fun i => ((Nat.divModEquiv e) (x i)).2

/-- Reconstruct the integer bundle from quotients and residues. -/
def rebuild (e : ℕ) [NeZero e] (r : I → Fin e) (q : I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (Nat.divModEquiv e).symm (q i, r i))

/-- The cost already committed by a residue vector. -/
def residueCost (w : I → ℕ) {e : ℕ} (r : I → Fin e) : ℕ :=
  ∑ i, (r i).val * w i

/-- The exact residual menu; no truncated subtraction is implicit. -/
abbrev Slice (w : I → ℕ) (B e : ℕ) (r : I → Fin e) :=
  {q : I →₀ ℕ // e * Finsupp.weight w q + residueCost w r ≤ B}

/-- A coordinate quotient/remainder equivalence on the existing bundle carrier. -/
def splitEquiv (e : ℕ) [NeZero e] : (I →₀ ℕ) ≃ (I → Fin e) × (I →₀ ℕ) where
  toFun x := (residue e x, quotient e x)
  invFun p := rebuild e p.1 p.2
  left_inv x := by
    ext i
    simpa only [rebuild, residue, quotient, Finsupp.equivFunOnFinite_symm_apply_apply,
      Prod.eta] using (Nat.divModEquiv e).symm_apply_apply (x i)
  right_inv p := by
    apply Prod.ext
    · funext i
      simpa only [residue, rebuild, Finsupp.equivFunOnFinite_symm_apply_apply]
        using congrArg Prod.snd ((Nat.divModEquiv e).apply_symm_apply (p.2 i, p.1 i))
    · ext i
      simpa only [quotient, rebuild, Finsupp.equivFunOnFinite_symm_apply_apply]
        using congrArg Prod.fst ((Nat.divModEquiv e).apply_symm_apply (p.2 i, p.1 i))

/-- Reconstruction pays the scaled quotient cost plus the exact residue cost. -/
theorem weight_rebuild (w : I → ℕ) (e : ℕ) [NeZero e]
    (r : I → Fin e) (q : I →₀ ℕ) :
    Finsupp.weight w (rebuild e r q) =
      e * Finsupp.weight w q + residueCost w r := by
  calc
    _ = ∑ i, (e * (q i * w i) + (r i).val * w i) := by
      rw [Finsupp.weight_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rebuild, Finsupp.equivFunOnFinite_symm_apply_apply,
        Nat.divModEquiv_symm_apply, smul_eq_mul]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finsupp.weight_eq_sum,
        smul_eq_mul, residueCost]

/-- The exact native bijection between feasible bundles and disjoint residual menus. -/
def budgetEquiv (w : I → ℕ) (B e : ℕ) [NeZero e] :
    BudgetBundle w B ≃ Σ r : I → Fin e, Slice w B e r := by
  let E : (I →₀ ℕ) ≃ (I → Fin e) × (I →₀ ℕ) := splitEquiv e
  have h (x : I →₀ ℕ) : Finsupp.weight w x ≤ B ↔
      e * Finsupp.weight w (E x).2 + residueCost w (E x).1 ≤ B := by
    have hback : rebuild e (E x).1 (E x).2 = x := E.symm_apply_apply x
    rw [← weight_rebuild w e, hback]
  exact (E.subtypeEquiv h).trans
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun r q => e * Finsupp.weight w q + residueCost w r ≤ B))

/-- A residue slice has an affordable quotient exactly when its residue alone is affordable. -/
theorem slice_nonempty_iff (w : I → ℕ) (B e : ℕ) (r : I → Fin e) :
    Nonempty (Slice w B e r) ↔ residueCost w r ≤ B := by
  constructor
  · rintro ⟨q⟩
    exact (Nat.le_add_left _ _).trans q.property
  · intro h
    exact ⟨⟨0, by simpa using h⟩⟩

/-- For an affordable residue only, the corresponding smaller integer budget is exact. -/
theorem slice_iff_budget (w : I → ℕ) (B e : ℕ) [NeZero e] (r : I → Fin e)
    (hr : residueCost w r ≤ B) (q : I →₀ ℕ) :
    e * Finsupp.weight w q + residueCost w r ≤ B ↔
      Finsupp.weight w q ≤ (B - residueCost w r) / e := by
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_neZero e), mul_comm (Finsupp.weight w q) e]
  omega

/-- Affordable slices are literally smaller budget menus. -/
def sliceBudgetEquiv (w : I → ℕ) (B e : ℕ) [NeZero e] (r : I → Fin e)
    (hr : residueCost w r ≤ B) :
    Slice w B e r ≃ BudgetBundle w ((B - residueCost w r) / e) :=
  (Equiv.refl (I →₀ ℕ)).subtypeEquiv (slice_iff_budget w B e r hr)

/-- Positive prices make the original menu finite. -/
theorem budget_finite (w : I → ℕ) (hw : ∀ i, w i ≠ 0) (B : ℕ) :
    Finite (BudgetBundle w B) :=
  Finsupp.finite_of_nat_weight_le w hw B

private def sliceToBudget (w : I → ℕ) (B e : ℕ) [NeZero e] (r : I → Fin e)
    (q : Slice w B e r) : BudgetBundle w B :=
  ⟨q.val, (Nat.le_mul_of_pos_left _ (Nat.pos_of_neZero e)).trans
    ((Nat.le_add_right _ _).trans q.property)⟩

/-- Positive prices make every quotient slice finite, even if it is empty. -/
theorem slice_finite (w : I → ℕ) (hw : ∀ i, w i ≠ 0)
    (B e : ℕ) [NeZero e] (r : I → Fin e) : Finite (Slice w B e r) := by
  letI := budget_finite w hw B
  exact Finite.of_injective (sliceToBudget w B e r)
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h))

/-- Exact count: sum the sizes of the genuine residue slices. -/
theorem budget_card_eq_sum (w : I → ℕ) (hw : ∀ i, w i ≠ 0)
    (B e : ℕ) [NeZero e] :
    Nat.card (BudgetBundle w B) = ∑ r : I → Fin e, Nat.card (Slice w B e r) := by
  letI (r : I → Fin e) : Finite (Slice w B e r) := slice_finite w hw B e r
  exact (Nat.card_congr (budgetEquiv w B e)).trans Nat.card_sigma

/-- Checkable count of one slice; the unaffordable branch has zero plans,
not the one empty bundle produced by truncated subtraction. -/
theorem slice_card (w : I → ℕ) (B e : ℕ) [NeZero e] (r : I → Fin e) :
    Nat.card (Slice w B e r) =
      if residueCost w r ≤ B then Nat.card (BudgetBundle w ((B - residueCost w r) / e))
      else 0 := by
  split_ifs with h
  · exact Nat.card_congr (sliceBudgetEquiv w B e r h)
  · haveI : IsEmpty (Slice w B e r) := not_nonempty_iff.mp
      (fun hn => h ((slice_nonempty_iff w B e r).mp hn))
    simp

/-- The donor's scale bound: increasing the budget by a factor e produces
at most e^(number of goods) times the earlier number of feasible bundles. -/
theorem budget_card_scale (w : I → ℕ) (hw : ∀ i, w i ≠ 0)
    (s e : ℕ) [NeZero e] :
    Nat.card (BudgetBundle w (e * s)) ≤ e ^ Nat.card I * Nat.card (BudgetBundle w s) := by
  letI := budget_finite w hw s
  let f (p : (Σ r : I → Fin e, Slice w (e * s) e r)) :
      (I → Fin e) × BudgetBundle w s :=
    ⟨p.1, ⟨p.2.val, Nat.le_of_mul_le_mul_left
      ((Nat.le_add_right _ _).trans p.2.property) (Nat.pos_of_neZero e)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨r, q⟩ ⟨r', q'⟩ h
    have hr : r = r' := congrArg Prod.fst h
    subst r'
    have hq : q = q' := Subtype.ext (congrArg (fun p => p.2.val) h)
    subst q'
    rfl
  calc
    _ = Nat.card (Σ r : I → Fin e, Slice w (e * s) e r) :=
      Nat.card_congr (budgetEquiv w (e * s) e)
    _ ≤ Nat.card ((I → Fin e) × BudgetBundle w s) :=
      Nat.card_le_card_of_injective f hf
    _ = _ := by rw [Nat.card_prod, Nat.card_fun]; simp

/-- A native constrained program for an arbitrary objective on integer bundles. -/
def procurementProgram (w : I → ℕ) (B : ℕ) (u : (I →₀ ℕ) → ℝ) :
    ConstrainedProgram (I →₀ ℕ) Unit Empty where
  objective := u
  ineq := fun _ x => (B : ℝ) - (Finsupp.weight w x : ℝ)
  eq := fun j _ => j.elim

/-- This native program admits precisely the integer budget menu. -/
theorem mem_feasible_iff (w : I → ℕ) (B : ℕ) (u : (I →₀ ℕ) → ℝ)
    (x : I →₀ ℕ) :
    x ∈ (procurementProgram w B u).feasible ↔ Finsupp.weight w x ≤ B := by
  constructor
  · intro h
    have h' : 0 ≤ (B : ℝ) - (Finsupp.weight w x : ℝ) := h.1 ()
    exact_mod_cast (sub_nonneg.mp h')
  · intro h
    refine ⟨fun _ => ?_, fun j => j.elim⟩
    change 0 ≤ (B : ℝ) - (Finsupp.weight w x : ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Exact solution test: compare the objective only on decoded, feasible slice
members; evaluating the objective at quotients alone is not justified. -/
theorem mem_solutions_iff_residues (w : I → ℕ) (B e : ℕ) [NeZero e]
    (u : (I →₀ ℕ) → ℝ) (x : I →₀ ℕ) :
    x ∈ (procurementProgram w B u).solutions ↔
      Finsupp.weight w x ≤ B ∧ ∀ r : I → Fin e, ∀ q : Slice w B e r,
        u (rebuild e r q.val) ≤ u x := by
  rw [ConstrainedProgram.mem_solutions_iff, mem_feasible_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun r q => hmax ?_⟩
    exact (mem_feasible_iff w B u _).2
      ((weight_rebuild w e r q.val).trans_le q.property)
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    intro y hy
    let p := budgetEquiv w B e ⟨y, (mem_feasible_iff w B u y).1 hy⟩
    have hb : rebuild e p.1 p.2.val = y := by
      exact congrArg Subtype.val ((budgetEquiv w B e).symm_apply_apply
        ⟨y, (mem_feasible_iff w B u y).1 hy⟩)
    simpa only [hb] using hmax p.1 p.2

/-- Positive unit costs and the zero bundle guarantee attainment of some
optimal decoded bundle for every real payoff function. -/
theorem exists_solution (w : I → ℕ) (hw : ∀ i, w i ≠ 0) (B : ℕ)
    (u : (I →₀ ℕ) → ℝ) : ∃ x, x ∈ (procurementProgram w B u).solutions := by
  classical
  letI := budget_finite w hw B
  letI := Fintype.ofFinite (BudgetBundle w B)
  let zeroBundle : BudgetBundle w B := ⟨0, by simp⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image
    (Finset.univ : Finset (BudgetBundle w B)) (fun q => u q.val)
    ⟨zeroBundle, Finset.mem_univ _⟩
  refine ⟨x.val, (ConstrainedProgram.mem_solutions_iff _).2
    ⟨(mem_feasible_iff w B u x.val).2 x.property, ?_⟩⟩
  intro y hy
  exact hx ⟨y, (mem_feasible_iff w B u y).1 hy⟩ (Finset.mem_univ _)

end MathEconLib.Examples.Optimization.IntegerBudgetResidues
