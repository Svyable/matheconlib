/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stable least-norm certificates for finite probability assessments

Eliminate one probability coordinate using total mass one. The squared
Euclidean norm of the full probability vector is strictly convex in the
remaining coordinates. For a fixed compact convex base and finitely many
closed convex restrictions, a feasible family has a unique least-norm
assessment. Helly's theorem gives a determining subfamily of size at most
the number of free coordinates. A fixed injective ordering of candidate
subfamilies gives stability under deleting only discarded restrictions.
Such a ranking into natural numbers is available on any fixed finite label
universe; for an unrestricted index type it is an explicit hypothesis.

This is an exact finite convex-set specialization of the least-norm
selection idea in Hanneke and Shaeiri, Hexagon 2701.00078v1, Lemma 3,
using classical Helly's theorem. It does not claim a stable compression
bound for arbitrary binary concept classes or a statistical error bound.
-/

namespace MathEconLibExamples.StableAssessment

open Set Finset BigOperators
open MathEconLib.Probability

@[expose] public noncomputable section

/-- Free coordinates for a probability vector with one additional residual cell. -/
abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The feasible base for the full probability simplex in free coordinates. -/
def simplex (d : ℕ) : Set (Coordinates d) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Squared Euclidean norm including the eliminated residual probability. -/
def energy {d : ℕ} (x : Coordinates d) : ℝ :=
  (1 - ∑ i, x i) ^ 2 + ∑ i, (x i) ^ 2

/-- Reconstruction in MEL's native distribution carrier. -/
def toLaw {d : ℕ} (x : Coordinates d) (hx : x ∈ simplex d) : FinDist (Fin (d + 1)) :=
  ⟨Fin.cons (1 - ∑ i, x i) x, by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact sub_nonneg.mpr hx.2
      · exact hx.1 j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring⟩

/-- The objective is exactly the squared norm of the reconstructed full law. -/
theorem energy_eq_law {d : ℕ} (x : Coordinates d) (hx : x ∈ simplex d) :
    energy x = ∑ i, ((toLaw x hx).pmf i) ^ 2 := by
  change energy x = ∑ i, (Fin.cons (1 - ∑ j, x j) x i) ^ 2
  simp only [energy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- There is no normalized law on zero cells. -/
theorem no_zero_cell_law : IsEmpty (FinDist (Fin 0)) := by
  constructor
  intro p
  have h := p.sum_one
  simp at h

/-- The one-cell simplex has constant energy one. -/
theorem energy_zero_dim (x : Coordinates 0) : energy x = 1 := by
  simp [energy]

/-- The full squared-norm objective is continuous in free coordinates. -/
theorem continuous_energy (d : ℕ) : Continuous (energy (d := d)) := by
  unfold energy
  fun_prop

/-- The scalar square is convex under a normalized nonnegative combination. -/
private theorem sq_combo_le (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have he : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - a - b) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [show 1 - a - b = 0 by linarith, zero_mul, add_zero] at he
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- The free-coordinate sum is linear. -/
private theorem sum_combo {d : ℕ} (x y : Coordinates d) (a b : ℝ) :
    ∑ i, (a • x + b • y) i = a * (∑ i, x i) + b * (∑ i, y i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- The residual coordinate preserves normalized affine combinations. -/
private theorem residual_combo {d : ℕ} (x y : Coordinates d) (a b : ℝ) (hab : a + b = 1) :
    1 - (∑ i, (a • x + b • y) i) =
      a * (1 - ∑ i, x i) + b * (1 - ∑ i, y i) := by
  rw [sum_combo]
  linear_combination -hab

/-- Convex combination inequality for the full square norm. -/
private theorem energy_combo_le {d : ℕ} (x y : Coordinates d) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    energy (a • x + b • y) ≤ a * energy x + b * energy y := by
  have h0 := sq_combo_le (1 - ∑ i, x i) (1 - ∑ i, y i) a b ha hb hab
  have hs : (∑ i, ((a • x + b • y) i) ^ 2) ≤
      a * (∑ i, (x i) ^ 2) + b * (∑ i, (y i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact sq_combo_le (x i) (y i) a b ha hb hab
  unfold energy
  rw [residual_combo x y a b hab]
  linarith

/-- Every strict energy sublevel is convex, including an empty sublevel. -/
theorem convex_energy_lt (d : ℕ) (r : ℝ) :
    Convex ℝ {x : Coordinates d | energy x < r} := by
  intro x hx y hy a b ha hb hab
  change energy (a • x + b • y) < r
  change energy x < r at hx
  change energy y < r at hy
  apply (energy_combo_le x y a b ha hb hab).trans_lt
  by_cases hzero : a = 0
  · have hone : b = 1 := by linarith
    simpa [hzero, hone] using hy
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
    calc
      a * energy x + b * energy y < a * r + b * r :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hpos)
          (mul_le_mul_of_nonneg_left hy.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]

/-- The midpoint of distinct coordinates has strictly lower energy than the
average of their energies. The eliminated coordinate adds convex slack. -/
theorem energy_midpoint_lt {d : ℕ} {x y : Coordinates d} (hxy : x ≠ y) :
    energy ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (energy x + energy y) / 2 := by
  have h0 := sq_combo_le (1 - ∑ i, x i) (1 - ∑ i, y i)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hdiff : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨j, hj⟩ := hdiff
  have hs : (∑ i, (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i) ^ 2) <
      (1 / 2 : ℝ) * (∑ i, (x i) ^ 2) + (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro i _
      exact sq_combo_le (x i) (y i) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      change ((1 / 2 : ℝ) * x j + (1 / 2 : ℝ) * y j) ^ 2 <
        (1 / 2 : ℝ) * (x j) ^ 2 + (1 / 2 : ℝ) * (y j) ^ 2
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hj)]
  unfold energy
  rw [residual_combo x y (1 / 2) (1 / 2) (by norm_num)]
  linarith

/-- A fixed base with only the restrictions indexed by the supplied subfamily. -/
def feasible {d : ℕ} {ι : Type*} (C : Set (Coordinates d))
    (H : ι → Set (Coordinates d)) (S : Finset ι) : Set (Coordinates d) :=
  C ∩ ⋂ i ∈ S, H i

/-- Membership in a finite restricted base. -/
theorem mem_feasible {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} {x : Coordinates d} :
    x ∈ feasible C H S ↔ x ∈ C ∧ ∀ i ∈ S, x ∈ H i := by
  simp [feasible]

/-- Keeping fewer constraints enlarges the feasible set. -/
theorem feasible_antitone {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S T : Finset ι} (h : S ⊆ T) :
    feasible C H T ⊆ feasible C H S := by
  intro x hx
  rw [mem_feasible] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (h hi)⟩

/-- The least-norm selection predicate, including feasibility of the selected point. -/
def Least {d : ℕ} {ι : Type*} (C : Set (Coordinates d))
    (H : ι → Set (Coordinates d)) (S : Finset ι) (x : Coordinates d) : Prop :=
  x ∈ feasible C H S ∧ ∀ y ∈ feasible C H S, energy x ≤ energy y

/-- A compact base and closed restrictions give attainment whenever feasible. -/
theorem exists_least {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} (hc : IsCompact C)
    (hh : ∀ i ∈ S, IsClosed (H i)) (hne : (feasible C H S).Nonempty) :
    ∃ x, Least C H S x := by
  have hclosed : IsClosed (⋂ i ∈ S, H i) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ hh i hi
  obtain ⟨x, hx, hmin⟩ := (hc.inter_right hclosed).exists_isMinOn hne
    (continuous_energy d).continuousOn
  exact ⟨x, hx, fun _ hy ↦ hmin hy⟩

/-- Convex restrictions make the attained minimum unique. -/
theorem least_unique {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} (hc : Convex ℝ C)
    (hh : ∀ i ∈ S, Convex ℝ (H i)) {x y : Coordinates d}
    (hx : Least C H S x) (hy : Least C H S y) : x = y := by
  by_contra hne
  have hxc := mem_feasible.mp hx.1
  have hyc := mem_feasible.mp hy.1
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ feasible C H S :=
    mem_feasible.mpr ⟨hc hxc.1 hyc.1 (by norm_num) (by norm_num) (by norm_num),
      fun i hi ↦ hh i hi (hxc.2 i hi) (hyc.2 i hi) (by norm_num) (by norm_num) (by norm_num)⟩
  have h₁ := hx.2 y hy.1
  have h₂ := hy.2 x hx.1
  have h₃ := hx.2 _ hm
  linarith [energy_midpoint_lt hne]

/-- At most d restrictions determine the same optimum in d free coordinates.
The original feasible point forces the strict - sublevel base into every
infeasible Helly subfamily. -/
theorem exists_determining {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} (hc : Convex ℝ C)
    (hh : ∀ i ∈ S, Convex ℝ (H i)) {x : Coordinates d}
    (hx : Least C H S x) : ∃ A ⊆ S, A.card ≤ d ∧ Least C H A x := by
  classical
  let F : Option ι → Set (Coordinates d)
    | none => C ∩ {y | energy y < energy x}
    | some i => H i
  have hcv : ∀ i ∈ S.insertNone, Convex ℝ (F i) := by
    intro i hi
    cases i with
    | none => exact hc.inter (convex_energy_lt d (energy x))
    | some i => exact hh i (Finset.some_mem_insertNone.mp hi)
  have hbad : ¬ (⋂ i ∈ S.insertNone, F i).Nonempty := by
    rintro ⟨y, hy⟩
    have hn := Set.mem_iInter₂.mp hy none Finset.none_mem_insertNone
    change y ∈ C ∧ energy y < energy x at hn
    have hf : y ∈ feasible C H S := mem_feasible.mpr
      ⟨hn.1, fun i hi ↦ Set.mem_iInter₂.mp hy (some i) (Finset.some_mem_insertNone.mpr hi)⟩
    exact (not_lt_of_ge (hx.2 y hf)) hn.2
  have hs : ∃ J ⊆ S.insertNone, J.card ≤ d + 1 ∧ ¬ (⋂ i ∈ J, F i).Nonempty := by
    by_contra! h
    apply hbad
    apply Convex.helly_theorem' (𝕜 := ℝ) hcv
    intro J hj hcard
    exact h J hj (by simpa [Module.finrank_fin_fun] using hcard)
  obtain ⟨J, hJ, hjc, hje⟩ := hs
  have hnone : none ∈ J := by
    by_contra hn
    apply hje
    refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    cases i with
    | none => exact (hn hi).elim
    | some i => exact (mem_feasible.mp hx.1).2 i (Finset.some_mem_insertNone.mp (hJ hi))
  let A := J.eraseNone
  have hAS : A ⊆ S := fun i hi ↦
    Finset.some_mem_insertNone.mp (hJ (Finset.mem_eraseNone.mp hi))
  refine ⟨A, hAS, ?_, feasible_antitone hAS hx.1, ?_⟩
  · rw [show A.card = J.card - 1 from Finset.card_eraseNone_of_mem hnone]
    omega
  · intro y hy
    by_contra! hlt
    apply hje
    refine ⟨y, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    cases i with
    | none => exact ⟨(mem_feasible.mp hy).1, hlt⟩
    | some i => exact (mem_feasible.mp hy).2 i (Finset.mem_eraseNone.mpr hi)

/-- Every intermediate family retaining a determining subfamily preserves
the selected optimum. -/
theorem least_of_between {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {A T S : Finset ι} {x : Coordinates d}
    (hAT : A ⊆ T) (hTS : T ⊆ S) (hxS : Least C H S x) (hxA : Least C H A x) :
    Least C H T x :=
  ⟨feasible_antitone hTS hxS.1, fun y hy ↦ hxA.2 y (feasible_antitone hAT hy)⟩

/-- Fixed ranking of finite candidate certificates, independent of the sample. -/
def First {d : ℕ} {ι : Type*} (C : Set (Coordinates d))
    (H : ι → Set (Coordinates d)) (rank : Finset ι → ℕ)
    (S A : Finset ι) (x : Coordinates d) : Prop :=
  A ⊆ S ∧ A.card ≤ d ∧ Least C H A x ∧
    ∀ B ⊆ S, B.card ≤ d → Least C H B x → rank A ≤ rank B

/-- Existence of the first determining subfamily in any fixed natural-number ranking. -/
theorem exists_first {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} (hc : Convex ℝ C)
    (hh : ∀ i ∈ S, Convex ℝ (H i)) (rank : Finset ι → ℕ) {x : Coordinates d}
    (hx : Least C H S x) : ∃ A, First C H rank S A x := by
  classical
  let candidates := S.powerset.filter (fun A ↦ A.card ≤ d ∧ Least C H A x)
  obtain ⟨B, hBS, hBc, hB⟩ := exists_determining hc hh hx
  have hne : candidates.Nonempty :=
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hBc, hB⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image candidates rank hne
  have hA' := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp hA'.1, hA'.2.1, hA'.2.2, ?_⟩
  intro B hBS hBc hB
  exact hmin B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hBc, hB⟩)

/-- Deleting only discarded constraints leaves the fixed-ranked certificate
still first. Injectivity makes any other first choice identical. -/
theorem first_stable {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {rank : Finset ι → ℕ}
    {A T S : Finset ι} {x : Coordinates d}
    (hAT : A ⊆ T) (hTS : T ⊆ S) (hx : First C H rank S A x) :
    First C H rank T A x :=
  ⟨hAT, hx.2.1, hx.2.2.1, fun B hB hcard hleast ↦
    hx.2.2.2 B (hB.trans hTS) hcard hleast⟩

/-- A fixed injective ranking rules out two different first certificates. -/
theorem first_unique {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {rank : Finset ι → ℕ} (hr : Function.Injective rank)
    {A B S : Finset ι} {x : Coordinates d}
    (hA : First C H rank S A x) (hB : First C H rank S B x) : A = B := by
  apply hr
  exact le_antisymm (hA.2.2.2 B hB.1 hB.2.1 hB.2.2.1)
    (hB.2.2.2 A hA.1 hA.2.1 hA.2.2.1)

/-- Exact stable selection without assuming a minimizer or a dimension oracle. -/
theorem stable_selection {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} (hc : IsCompact C)
    (hcv : Convex ℝ C) (hh : ∀ i ∈ S, IsClosed (H i))
    (hhv : ∀ i ∈ S, Convex ℝ (H i)) (hne : (feasible C H S).Nonempty)
    (rank : Finset ι → ℕ) (hr : Function.Injective rank) :
    ∃ x A, Least C H S x ∧ First C H rank S A x ∧
      ∀ T, A ⊆ T → T ⊆ S →
        Least C H T x ∧ First C H rank T A x ∧
        (∀ y, Least C H T y → y = x) ∧
        ∀ B, First C H rank T B x → B = A := by
  obtain ⟨x, hx⟩ := exists_least hc hh hne
  obtain ⟨A, hA⟩ := exists_first hcv hhv rank hx
  refine ⟨x, A, hx, hA, ?_⟩
  intro T hAT hTS
  have hxT := least_of_between hAT hTS hx hA.2.2.1
  have hAT' := first_stable hAT hTS hA
  exact ⟨hxT, hAT', fun y hy ↦ least_unique hcv (fun i hi ↦ hhv i (hTS hi)) hy hxT,
    fun B hB ↦ first_unique hr hB hAT'⟩

/-- The free-coordinate simplex is a closed subset of the compact unit box. -/
theorem simplex_compact (d : ℕ) : IsCompact (simplex d) := by
  have he : simplex d =
      (⋂ i : Fin d, {x : Coordinates d | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [simplex]
  have hsum : Continuous (fun x : Coordinates d ↦ ∑ i, x i) := by
    fun_prop
  have hclosed : IsClosed (simplex d) := by
    rw [he]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le hsum continuous_const)
  have hbox : simplex d ⊆ Set.Icc (0 : Coordinates d) 1 := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro i
    exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hbox

/-- The free-coordinate simplex is convex. -/
theorem simplex_convex (d : ℕ) : Convex ℝ (simplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  rw [sum_combo]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]

/-- Native probability assessments are selected whenever the fixed compact
convex base lies in the probability simplex. -/
theorem stable_probability_assessment {d : ℕ} {ι : Type*} {C : Set (Coordinates d)}
    {H : ι → Set (Coordinates d)} {S : Finset ι} (hs : C ⊆ simplex d)
    (hc : IsCompact C) (hcv : Convex ℝ C) (hh : ∀ i ∈ S, IsClosed (H i))
    (hhv : ∀ i ∈ S, Convex ℝ (H i)) (hne : (feasible C H S).Nonempty)
    (rank : Finset ι → ℕ) (hr : Function.Injective rank) :
    ∃ (x : Coordinates d) (hxs : x ∈ simplex d) (A : Finset ι),
      Least C H S x ∧ First C H rank S A x ∧ energy x = ∑ i, ((toLaw x hxs).pmf i) ^ 2 ∧
      ∀ T, A ⊆ T → T ⊆ S →
        Least C H T x ∧ First C H rank T A x ∧
        (∀ y, Least C H T y → y = x) ∧
        ∀ B, First C H rank T B x → B = A := by
  obtain ⟨x, A, hx, hA, hst⟩ := stable_selection hc hcv hh hhv hne rank hr
  have hxs := hs (mem_feasible.mp hx.1).1
  exact ⟨x, hxs, A, hx, hA, energy_eq_law x hxs, hst⟩

/-- A continuous linear price restriction with an affine threshold is closed. -/
theorem halfspace_closed {d : ℕ} (a : Coordinates d →L[ℝ] ℝ) (b : ℝ) :
    IsClosed {x | a x ≤ b} :=
  isClosed_le a.continuous continuous_const

/-- A continuous linear price restriction with an affine threshold is convex. -/
theorem halfspace_convex {d : ℕ} (a : Coordinates d →L[ℝ] ℝ) (b : ℝ) :
    Convex ℝ {x | a x ≤ b} := by
  intro x hx y hy u v hu hv huv
  change a x ≤ b at hx
  change a y ≤ b at hy
  change a (u • x + v • y) ≤ b
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    u * a x + v * a y ≤ u * b + v * b :=
      add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = b := by rw [← add_mul, huv, one_mul]

/-- Energy of the constant free-coordinate schedule. -/
private theorem const_energy {d : ℕ} (q : ℝ) :
    energy (fun _ : Fin d ↦ q) = (1 - (d : ℝ) * q) ^ 2 + (d : ℝ) * q ^ 2 := by
  simp [energy, nsmul_eq_mul]

/-- The full d lower-bound restrictions determine the constant free-coordinate
law when the residual cell is smaller than each constrained cell. -/
theorem quota_least {d : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (hres : 0 ≤ 1 - (d : ℝ) * q) (hstrict : 1 - (d : ℝ) * q < q) :
    Least (simplex d) (fun i : Fin d ↦ {x | q ≤ x i}) Finset.univ (fun _ ↦ q) := by
  refine ⟨mem_feasible.mpr ⟨⟨fun _ ↦ hq, ?_⟩, fun _ _ ↦ by change q ≤ q; exact le_rfl⟩, ?_⟩
  · simpa [nsmul_eq_mul] using (sub_nonneg.mp hres)
  · intro x hx
    have hi : ∀ i, q ≤ x i := fun i ↦ (mem_feasible.mp hx).2 i (Finset.mem_univ i)
    have hsum : (d : ℝ) * q ≤ ∑ i, x i := by
      simpa [nsmul_eq_mul] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ ↦ hi i))
    have htail : (d : ℝ) * q ^ 2 + 2 * q * ((∑ i, x i) - (d : ℝ) * q) ≤ ∑ i, (x i) ^ 2 := by
      calc
        _ = ∑ i : Fin d, (q ^ 2 + 2 * q * (x i - q)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (x i - q)])
    rw [const_energy]
    unfold energy
    have hz : 0 ≤ (∑ i, x i) - (d : ℝ) * q := sub_nonneg.mpr hsum
    nlinarith [sq_nonneg ((∑ i, x i) - (d : ℝ) * q),
      mul_nonneg (sub_nonneg.mpr hstrict.le) hz]

/-- Deleting any one of the d strict quota constraints permits a strictly
smaller squared norm. Pool half the gap with the residual cell. Thus the
d-coordinate Helly bound is sharp, not merely an upper bound. -/
theorem quota_all_necessary {d : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (hres : 0 ≤ 1 - (d : ℝ) * q) (hstrict : 1 - (d : ℝ) * q < q)
    (A : Finset (Fin d)) (hA : A ≠ Finset.univ) :
    ¬ Least (simplex d) (fun i : Fin d ↦ {x | q ≤ x i}) A (fun _ ↦ q) := by
  classical
  intro hleast
  have hj : ∃ j : Fin d, j ∉ A := by
    by_contra! h
    apply hA
    ext i
    simp [h i]
  obtain ⟨j, hj⟩ := hj
  let r := 1 - (d : ℝ) * q
  let m := (q + r) / 2
  let y : Coordinates d := fun i ↦ if i = j then m else q
  have hsum : ∑ i, y i = (d : ℝ) * q + m - q := by
    calc
      _ = ∑ i : Fin d, (q + (if i = j then m - q else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j <;> simp [y, h]
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]; ring
  have hsq : ∑ i, (y i) ^ 2 = (d : ℝ) * q ^ 2 + m ^ 2 - q ^ 2 := by
    calc
      _ = ∑ i : Fin d, (q ^ 2 + (if i = j then m ^ 2 - q ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j <;> simp [y, h]
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]; ring
  have hy : y ∈ feasible (simplex d) (fun i : Fin d ↦ {x | q ≤ x i}) A := by
    apply mem_feasible.mpr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : i = j
      · simp [y, h, m, r]
        linarith
      · simp [y, h, hq]
    · rw [hsum]
      dsimp [m, r]
      linarith
    · intro i hi
      have hn : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [y, hn]
  have hmin := hleast.2 y hy
  rw [const_energy] at hmin
  unfold energy at hmin
  rw [hsum, hsq] at hmin
  dsimp [m, r] at hmin
  have hgap : 0 < q - (1 - (d : ℝ) * q) := sub_pos.mpr hstrict
  nlinarith [sq_pos_of_ne_zero hgap.ne']

end

end MathEconLibExamples.StableAssessment
