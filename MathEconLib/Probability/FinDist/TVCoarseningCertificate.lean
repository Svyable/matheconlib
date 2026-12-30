/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Coupling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact marginal cancellation under deterministic coarsening

An optional companion to Bo Cowgill's MathEconLib #1993 at 558dfe5a. For two
finite laws the signed mass differences within each fiber split into their
positive and negative parts. The loss of total variation is the sum of the
smaller part in each fiber. This concerns the two marginal laws, not gross
flows under a supplied coupling (#1214, #1473). No new information carrier
or change to the existing map / total-variation API is needed.

For the Dobrushin row-pair comparison in #1014, a projected row pair retains
its entire TV exactly when no fiber contains discrepancies of opposite
sign. This is a row-level criterion; a loss on just one maximizing pair
does not establish strict contraction of the overall coefficient if another
maximizing pair retains its distance.
-/

@[expose] public noncomputable section

open BigOperators

namespace MathEconLib.Probability.FinDist.TVCoarsening

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The total positive discrepancy in a fiber of the map. -/
def positiveMass (p q : FinDist α) (f : α → β) (b : β) : ℝ :=
  ∑ a with f a = b, max (p.pmf a - q.pmf a) 0

/-- The total negative discrepancy in a fiber, in absolute value. -/
def negativeMass (p q : FinDist α) (f : α → β) (b : β) : ℝ :=
  ∑ a with f a = b, max (q.pmf a - p.pmf a) 0

omit [Fintype β] in
private theorem positiveMass_nonneg (p q : FinDist α) (f : α → β) (b : β) :
    0 ≤ positiveMass p q f b :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

omit [Fintype β] in
private theorem negativeMass_nonneg (p q : FinDist α) (f : α → β) (b : β) :
    0 ≤ negativeMass p q f b :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

private theorem parts (a b : ℝ) :
    a - b = max (a - b) 0 - max (b - a) 0 ∧
    |a - b| = max (a - b) 0 + max (b - a) 0 := by
  rcases le_total a b with h | h
  · simp only [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨by ring, by ring⟩
  · simp only [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨by ring, by ring⟩

private theorem abs_sub_eq_add_sub_two_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

private theorem sum_fibers (f : α → β) (v : α → ℝ) :
    (∑ b, ∑ a with f a = b, v a) = ∑ a, v a := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem map_sub_eq_parts (p q : FinDist α) (f : α → β) (b : β) :
    (p.map f).pmf b - (q.map f).pmf b =
      positiveMass p q f b - negativeMass p q f b := by
  unfold positiveMass negativeMass
  simp only [pmf_eq_coe, map_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ (parts (p a) (q a)).1

/-- Exact loss in total variation under deterministic coarsening: the
positive and negative discrepancies cancel only within their common fiber. -/
theorem tv_sub_map_tv_eq_cancellation (p q : FinDist α) (f : α → β) :
    p.tv q - (p.map f).tv (q.map f) =
      ∑ b, min (positiveMass p q f b) (negativeMass p q f b) := by
  classical
  have hFine : (∑ a, |p.pmf a - q.pmf a|) =
      ∑ b, (positiveMass p q f b + negativeMass p q f b) := by
    rw [← sum_fibers f (fun a ↦ |p.pmf a - q.pmf a|)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold positiveMass negativeMass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (parts (p.pmf a) (q.pmf a)).2
  have hCoarse : (∑ b, |(p.map f).pmf b - (q.map f).pmf b|) =
      ∑ b, (positiveMass p q f b + negativeMass p q f b -
        2 * min (positiveMass p q f b) (negativeMass p q f b)) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sub_eq_parts]
    exact abs_sub_eq_add_sub_two_min _ _
  simp only [FinDist.tv, hFine, hCoarse, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Equality can hold for a noninjective map. It holds precisely when
every fiber has only discrepancies of one sign (zeros are allowed). -/
theorem tv_eq_map_tv_iff_no_opposite (p q : FinDist α) (f : α → β) :
    p.tv q = (p.map f).tv (q.map f) ↔
      ∀ x y, f x = f y → q.pmf x < p.pmf x → q.pmf y ≤ p.pmf y := by
  classical
  rw [← sub_eq_zero, tv_sub_map_tv_eq_cancellation]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    le_min (positiveMass_nonneg p q f b) (negativeMass_nonneg p q f b)]
  simp only [Finset.mem_univ, true_imp_iff]
  constructor
  · intro h x y hxy hx
    by_contra hy
    have hy' : p.pmf y < q.pmf y := lt_of_not_ge hy
    have hP : max (p.pmf x - q.pmf x) 0 ≤ positiveMass p q f (f x) := by
      unfold positiveMass
      have hxmem : x ∈ Finset.univ.filter (fun a : α ↦ f a = f x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact Finset.single_le_sum (fun a _ ↦ le_max_right (p.pmf a - q.pmf a) 0) hxmem
    have hN : max (q.pmf y - p.pmf y) 0 ≤ negativeMass p q f (f x) := by
      unfold negativeMass
      have hymem : y ∈ Finset.univ.filter (fun a : α ↦ f a = f x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
      exact Finset.single_le_sum (fun a _ ↦ le_max_right (q.pmf a - p.pmf a) 0) hymem
    have hP' := ((sub_pos.mpr hx).trans_le (le_max_left _ _)).trans_le hP
    have hN' := ((sub_pos.mpr hy').trans_le (le_max_left _ _)).trans_le hN
    exact (ne_of_gt (lt_min hP' hN')) (h (f x))
  · intro h b
    by_cases hp : ∃ x, f x = b ∧ q.pmf x < p.pmf x
    · obtain ⟨x, hxb, hx⟩ := hp
      have hN : negativeMass p q f b = 0 := by
        unfold negativeMass
        apply Finset.sum_eq_zero
        intro y hy
        exact max_eq_right (sub_nonpos.mpr (h x y
          (hxb.trans (Finset.mem_filter.mp hy).2.symm) hx))
      rw [hN, min_eq_right (positiveMass_nonneg p q f b)]
    · have hP : positiveMass p q f b = 0 := by
        unfold positiveMass
        apply Finset.sum_eq_zero
        intro x hx
        have hle : p.pmf x ≤ q.pmf x :=
          le_of_not_gt fun hlt ↦ hp ⟨x, (Finset.mem_filter.mp hx).2, hlt⟩
        exact max_eq_right (sub_nonpos.mpr hle)
      rw [hP, min_eq_left (negativeMass_nonneg p q f b)]

section Examples

/-- The fine law has half its mass at each even label. -/
def evenLaw : FinDist (Fin 4) :=
  ⟨fun x ↦ if x = 0 ∨ x = 2 then 1 / 2 else 0,
    fun x ↦ by fin_cases x <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

/-- The comparison law has half its mass at each odd label. -/
def oddLaw : FinDist (Fin 4) :=
  ⟨fun x ↦ if x = 1 ∨ x = 3 then 1 / 2 else 0,
    fun x ↦ by fin_cases x <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

private theorem evenLaw_apply (x : Fin 4) :
    evenLaw x = if x = 0 ∨ x = 2 then (1 / 2 : ℝ) else 0 := rfl

private theorem oddLaw_apply (x : Fin 4) :
    oddLaw x = if x = 1 ∨ x = 3 then (1 / 2 : ℝ) else 0 := rfl

/-- Merge the two even labels and merge the two odd labels. -/
def signMap (x : Fin 4) : Bool := if x = 0 ∨ x = 2 then false else true

/-- Merge labels zero and one, and labels two and three. -/
def blockMap (x : Fin 4) : Bool := if x = 0 ∨ x = 1 then false else true

/-- The original distance is one, and a noninjective sign-preserving map
keeps that entire distance. -/
theorem noninjective_preserves :
    ¬ Function.Injective signMap ∧ evenLaw.tv oddLaw = 1 ∧
      (evenLaw.map signMap).tv (oddLaw.map signMap) = evenLaw.tv oddLaw := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (by decide : (0 : Fin 4) ≠ 2)
      (h (by norm_num [signMap] : signMap 0 = signMap 2))
  · norm_num [FinDist.tv, evenLaw_apply, oddLaw_apply, Fin.sum_univ_succ]
  · symm
    apply (tv_eq_map_tv_iff_no_opposite evenLaw oddLaw signMap).mpr
    intro x y hxy hx
    fin_cases x <;> fin_cases y <;> norm_num [signMap, evenLaw_apply, oddLaw_apply] at *

/-- An off-diagonal coupling pairing zero with three and two with one. -/
def crossJoint : FinDist (Fin 4 × Fin 4) :=
  ⟨fun x ↦ if x = (0, 3) ∨ x = (2, 1) then 1 / 2 else 0,
    fun x ↦ by
      change 0 ≤ (if x = (0, 3) ∨ x = (2, 1) then (1 / 2 : ℝ) else 0)
      split_ifs <;> norm_num,
    by rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_succ]⟩

private theorem crossJoint_apply (x : Fin 4 × Fin 4) :
    crossJoint x = if x = (0, 3) ∨ x = (2, 1) then (1 / 2 : ℝ) else 0 := rfl

/-- A maximal fine coupling need not stay maximal after applying the map:
this one has coarse disagreement one, although the coarsened laws agree. -/
theorem maximal_coupling_loses_maximality :
    crossJoint.map Prod.fst = evenLaw ∧ crossJoint.map Prod.snd = oddLaw ∧
      crossJoint.probEvent {x | x.1 ≠ x.2} = evenLaw.tv oddLaw ∧
      (evenLaw.map blockMap).tv (oddLaw.map blockMap) <
        crossJoint.probEvent {x | blockMap x.1 ≠ blockMap x.2} := by
  have hFine : evenLaw.tv oddLaw = 1 := noninjective_preserves.2.1
  have hEq : evenLaw.map blockMap = oddLaw.map blockMap := by
    apply FinDist.ext
    intro b
    rw [map_pmf_eq_probEvent, map_pmf_eq_probEvent, probEvent_eq_sum_ite,
      probEvent_eq_sum_ite]
    cases b <;> norm_num [Set.mem_ofPred_eq, Fin.sum_univ_succ, evenLaw_apply,
      oddLaw_apply, blockMap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply FinDist.ext
    intro a
    rw [map_pmf_eq_probEvent, probEvent_eq_sum_ite]
    fin_cases a <;> norm_num [Set.mem_ofPred_eq, Fintype.sum_prod_type,
      Fin.sum_univ_succ, crossJoint_apply, evenLaw_apply]
  · apply FinDist.ext
    intro a
    rw [map_pmf_eq_probEvent, probEvent_eq_sum_ite]
    fin_cases a <;> norm_num [Set.mem_ofPred_eq, Fintype.sum_prod_type,
      Fin.sum_univ_succ, crossJoint_apply, oddLaw_apply]
  · rw [hFine]
    rw [probEvent_eq_sum_ite]
    norm_num [Set.mem_ofPred_eq, Fintype.sum_prod_type,
      Fin.sum_univ_succ, crossJoint_apply]
  · rw [hEq]
    rw [probEvent_eq_sum_ite]
    norm_num [FinDist.tv, Set.mem_ofPred_eq, Fintype.sum_prod_type,
      Fin.sum_univ_succ, crossJoint_apply, blockMap]

end Examples

end MathEconLib.Probability.FinDist.TVCoarsening
