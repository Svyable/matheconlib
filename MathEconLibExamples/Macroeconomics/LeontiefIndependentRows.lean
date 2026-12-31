/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row-independent uncertainty in finite Leontief technologies

For a finite nonempty family of nonnegative productive matrices that is
closed under replacing one row by that of another admitted matrix, every
nonnegative final demand has one member of the family whose least plan
is simultaneously feasible for the entire family.

The proof selects a member maximizing the sum of the gross requirements.
A profitable row replacement would produce a strictly larger sum, using
the existing Leontief comparison theorem. This generalizes the single
upper-corner argument to row-independent uncertainty without requiring
an entrywise largest admitted matrix.

References: V. D. Blondel and Y. Nesterov (2009), *Polynomial-time
computation of the joint spectral radius for some sets of nonnegative
matrices*, SIAM Journal on Matrix Analysis and Applications,
DOI 10.1137/080723764, §4.1; V. Kozyakin (2016), *Hourglass alternative and the finiteness conjecture
for the spectral characteristics of sets of non-negative matrices*
(arXiv:1507.00492).
The proof is an independent finite-dimensional application of the
native comparison principle. No novelty or complexity claim.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.Leontief

open Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Replace row i of A by the corresponding row of B. -/
def rowSplice (A B : Matrix I I ℝ) (i : I) : Matrix I I ℝ :=
  fun j k => if j = i then B j k else A j k

/-- Row replacement affects only the corresponding component of the input bill. -/
theorem rowSplice_mulVec (A B : Matrix I I ℝ) (i j : I) (x : I → ℝ) :
    (rowSplice A B i *ᵥ x) j =
      if j = i then (B *ᵥ x) j else (A *ᵥ x) j := by
  by_cases h : j = i <;> simp [rowSplice, mulVec, dotProduct, h]

/-- The exact output requirement of one productive technology. -/
def requiredPlan (A : Matrix I I ℝ) (d : I → ℝ) : I → ℝ :=
  (1 - A)⁻¹ *ᵥ d

/-- For a nonnegative productive technology, the native inverse plan meets
the demand exactly. -/
theorem requiredPlan_net {A : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hp : Productive A) (d : I → ℝ) : (1 - A) *ᵥ requiredPlan A d = d := by
  unfold requiredPlan
  rw [mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ((inverse_iff ha).mp hp).1), one_mulVec]

/-- Nonnegative final demand has a nonnegative least plan. -/
theorem requiredPlan_nonneg {A : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hp : Productive A) {d : I → ℝ} (hd : 0 ≤ d) : 0 ≤ requiredPlan A d := by
  simpa [requiredPlan] using inputs_mono ((inverse_iff ha).mp hp).2 hd

/-- One technology in a finite row-splice-closed family maximizes the
input requirements of its own exact output vector across the whole family.
Choosing a maximal sum of required outputs proves the assertion. -/
theorem exists_worst_requiredPlan (F : Finset (Matrix I I ℝ)) (hF : F.Nonempty)
    (hsplice : ∀ A ∈ F, ∀ B ∈ F, ∀ i, rowSplice A B i ∈ F)
    (ha : ∀ A ∈ F, ∀ i j, 0 ≤ A i j)
    (hp : ∀ A ∈ F, Productive A) (d : I → ℝ) (hd : 0 ≤ d) :
    ∃ A ∈ F, 0 ≤ requiredPlan A d ∧
      ∀ B ∈ F, B *ᵥ requiredPlan A d ≤ A *ᵥ requiredPlan A d := by
  classical
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image F
    (fun T => ∑ i, requiredPlan T d i) hF
  let x := requiredPlan A d
  have hnetA : (1 - A) *ᵥ x = d := requiredPlan_net (ha A hA) (hp A hA) d
  refine ⟨A, hA, requiredPlan_nonneg (ha A hA) (hp A hA) hd, ?_⟩
  intro B hB i
  change (B *ᵥ x) i ≤ (A *ᵥ x) i
  by_contra! hbad
  let C := rowSplice A B i
  have hC : C ∈ F := hsplice A hA B hB i
  have hnetC : (1 - C) *ᵥ requiredPlan C d = d :=
    requiredPlan_net (ha C hC) (hp C hC) d
  have hnet_le : (1 - C) *ᵥ x ≤ d := by
    rw [← hnetA, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    intro j
    simp only [Pi.sub_apply]
    change x j - (rowSplice A B i *ᵥ x) j ≤ x j - (A *ᵥ x) j
    rw [rowSplice_mulVec]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact sub_le_sub_left hbad.le _
    · simp [h]
  have hcmp : x ≤ requiredPlan C d :=
    compare_plans (ha C hC) (hp C hC) (hnet_le.trans hnetC.ge)
  have heq : x = requiredPlan C d := by
    funext j
    apply le_antisymm (hcmp j)
    by_contra! hlt
    have hsum : (∑ k, x k) < ∑ k, requiredPlan C d k :=
      Finset.sum_lt_sum (fun k _ => hcmp k) ⟨j, Finset.mem_univ _, hlt⟩
    exact (not_lt_of_ge (hmax C hC)) hsum
  have hnetCx : (1 - C) *ᵥ x = d := by rw [heq, hnetC]
  rw [sub_mulVec, one_mulVec] at hnetA hnetCx
  have h1 := congrFun hnetA i
  have h2 := congrFun hnetCx i
  simp only [Pi.sub_apply] at h1 h2
  change x i - (rowSplice A B i *ᵥ x) i = d i at h2
  rw [rowSplice_mulVec, if_pos rfl] at h2
  linarith

/-- The selected technology's plan is the coordinatewise least plan
meeting the fixed final demand in every admitted technology. -/
theorem exists_robust_least_plan (F : Finset (Matrix I I ℝ)) (hF : F.Nonempty)
    (hsplice : ∀ A ∈ F, ∀ B ∈ F, ∀ i, rowSplice A B i ∈ F)
    (ha : ∀ A ∈ F, ∀ i j, 0 ≤ A i j)
    (hp : ∀ A ∈ F, Productive A) (d : I → ℝ) (hd : 0 ≤ d) :
    ∃ A ∈ F, IsLeast {y : I → ℝ | 0 ≤ y ∧ ∀ B ∈ F, d ≤ (1 - B) *ᵥ y}
      (requiredPlan A d) := by
  obtain ⟨A, hA, hx, hdom⟩ := exists_worst_requiredPlan F hF hsplice ha hp d hd
  have hnet := requiredPlan_net (ha A hA) (hp A hA) d
  refine ⟨A, hA, ⟨hx, ?_⟩, ?_⟩
  · intro B hB
    rw [← hnet, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    intro i
    exact sub_le_sub_left (hdom B hB i) _
  · rintro y ⟨_, hy⟩
    exact compare_plans (ha A hA) (hp A hA) (hnet.le.trans (hy A hA))

/-- The same robust plan minimizes all fixed nonnegative primary resource
requirements, with an attaining technology in the family. -/
theorem exists_robust_resource_minimum {R : Type*}
    (F : Finset (Matrix I I ℝ)) (hF : F.Nonempty)
    (hsplice : ∀ A ∈ F, ∀ B ∈ F, ∀ i, rowSplice A B i ∈ F)
    (ha : ∀ A ∈ F, ∀ i j, 0 ≤ A i j)
    (hp : ∀ A ∈ F, Productive A) (d : I → ℝ) (hd : 0 ≤ d)
    (H : Matrix R I ℝ) (hH : ∀ r i, 0 ≤ H r i) :
    ∃ A ∈ F, IsLeast {z | ∃ y : I → ℝ, 0 ≤ y ∧
      (∀ B ∈ F, d ≤ (1 - B) *ᵥ y) ∧ z = H *ᵥ y}
      (H *ᵥ requiredPlan A d) := by
  obtain ⟨A, hA, hleast⟩ := exists_robust_least_plan F hF hsplice ha hp d hd
  refine ⟨A, hA, ⟨_, hleast.1.1, hleast.1.2, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, hB, rfl⟩ r
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hleast.2 ⟨hy, hB⟩ i) (hH r i)

/-- All technologies being individually productive is equivalent to one
common strictly positive surplus certificate under independent rows.
Using unit final demand gives the common witness explicitly. -/
theorem all_productive_iff_common_surplus (F : Finset (Matrix I I ℝ))
    (hF : F.Nonempty)
    (hsplice : ∀ A ∈ F, ∀ B ∈ F, ∀ i, rowSplice A B i ∈ F)
    (ha : ∀ A ∈ F, ∀ i j, 0 ≤ A i j) :
    (∀ A ∈ F, Productive A) ↔ ∃ w : I → ℝ, (∀ i, 0 < w i) ∧
      ∀ A ∈ F, ∀ i, (A *ᵥ w) i < w i := by
  constructor
  · intro hp
    obtain ⟨A, hA, hx, hdom⟩ := exists_worst_requiredPlan F hF hsplice ha hp
      (1 : I → ℝ) (fun _ => zero_le_one)
    let w := requiredPlan A 1
    have hnet : (1 - A) *ᵥ w = 1 := requiredPlan_net (ha A hA) (hp A hA) 1
    rw [sub_mulVec, one_mulVec] at hnet
    have hs (i : I) : (A *ᵥ w) i < w i := by
      have hi := congrFun hnet i
      simp only [Pi.sub_apply, Pi.one_apply] at hi
      linarith
    have hn : 0 ≤ A *ᵥ w := by
      simpa using inputs_mono (ha A hA) hx
    exact ⟨w, fun i => (hn i).trans_lt (hs i),
      fun B hB i => (hdom B hB i).trans_lt (hs i)⟩
  · rintro ⟨w, hw, h⟩ A hA
    exact ⟨w, hw, h A hA⟩

/-- The same condition in native complex spectral-radius coordinates. -/
theorem all_radius_lt_one_iff_common_surplus (F : Finset (Matrix I I ℝ))
    (hF : F.Nonempty)
    (hsplice : ∀ A ∈ F, ∀ B ∈ F, ∀ i, rowSplice A B i ∈ F)
    (ha : ∀ A ∈ F, ∀ i j, 0 ≤ A i j) :
    (∀ A ∈ F, radius A < 1) ↔ ∃ w : I → ℝ, (∀ i, 0 < w i) ∧
      ∀ A ∈ F, ∀ i, (A *ᵥ w) i < w i := by
  rw [← all_productive_iff_common_surplus F hF hsplice ha]
  exact ⟨fun h A hA => (spectral_iff (ha A hA)).2 (h A hA),
    fun h A hA => (spectral_iff (ha A hA)).1 (h A hA)⟩

end MathEconLibExamples.Leontief
