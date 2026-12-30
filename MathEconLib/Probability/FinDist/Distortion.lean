/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite distorted upper-tail risk and event discrepancy

For losses in [0,1], the finite Choquet integral of a distorted survival function
is an exact sum over ascending distinct interior loss levels. The worst difference
between two such integrals is precisely the largest distorted event difference:
an indicator loss attains it. This elementary layer-cake argument does not need
continuity of the distortion; the bound itself even holds without monotonicity.
For the usual distortion-risk interpretation require monotonicity and h(0)=0,h(1)=1.

Classical distortion-risk background: Wang, Wei and Willmot (2019),
https://www.math.uwaterloo.ca/~wang/papers/2019Wang-Wei-Willmot-MOR.pdf.
The native finite event API is motivated by MEL #1376; no donor code copied.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace MathEconLib.Probability.FinDist

variable {Ω : Type*} [Fintype Ω]

/-- Indicator loss taking values zero and one. -/
def unitLoss (A : Finset Ω) (x : Ω) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

/-- Distinct internal loss levels in increasing order. Both endpoints are implicit. -/
def distortionLevels (X : Ω → ℝ) : List ℝ :=
  ((Finset.univ.image X).filter fun t ↦ 0 < t ∧ t < 1).sort

/-- Exact integration of the upper-level event on the intervals between the given
levels. Using inclusive right endpoints fixes the value on every interval. -/
def distortionLayer (P : FinDist Ω) (h : ℝ → ℝ) (X : Ω → ℝ) :
    ℝ → List ℝ → ℝ
  | a, [] => (1-a) * h (P.probEvent {x | 1 ≤ X x})
  | a, b::bs => (b-a) * h (P.probEvent {x | b ≤ X x}) +
      distortionLayer P h X b bs

/-- Finite distorted loss integral on the unit interval. -/
def distortionRisk (P : FinDist Ω) (h : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  distortionLayer P h X 0 (distortionLevels X)

/-- Distorted probability difference for one event. -/
def distortionEventGap (P Q : FinDist Ω) (h : ℝ → ℝ) (A : Finset Ω) : ℝ := by
  classical
  exact |h (P.probEvent (A : Set Ω)) - h (Q.probEvent (A : Set Ω))|

private theorem level_gap_le (P Q : FinDist Ω) (h : ℝ → ℝ) (X : Ω → ℝ)
    {D : ℝ} (hD : ∀ A : Finset Ω, distortionEventGap P Q h A ≤ D) (b : ℝ) :
    |h (P.probEvent {x | b ≤ X x}) - h (Q.probEvent {x | b ≤ X x})| ≤ D := by
  classical
  let A := Finset.univ.filter (fun x ↦ b ≤ X x)
  have hA : (A : Set Ω) = {x | b ≤ X x} := by
    ext x
    simp [A]
  simpa only [distortionEventGap,hA] using hD A

private theorem distortionLayer_gap (P Q : FinDist Ω) (h : ℝ → ℝ) (X : Ω → ℝ)
    {D : ℝ} (hD : ∀ A : Finset Ω, distortionEventGap P Q h A ≤ D)
    (l : List ℝ) (a : ℝ) (ha : a ≤ 1)
    (hs : l.Pairwise (· ≤ ·))
    (hlo : ∀ b ∈ l, a ≤ b) (hhi : ∀ b ∈ l, b ≤ 1) :
    |distortionLayer P h X a l - distortionLayer Q h X a l| ≤ (1-a)*D := by
  induction l generalizing a with
  | nil =>
    simp only [distortionLayer, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_mul_of_nonneg_left (level_gap_le P Q h X hD 1) (sub_nonneg.mpr ha)
  | cons b bs ih =>
    have hab := hlo b (List.mem_cons_self)
    have hb1 := hhi b (List.mem_cons_self)
    have hp := List.pairwise_cons.mp hs
    have hr := ih b hb1 hp.2 hp.1 (fun c hc ↦ hhi c (List.mem_cons_of_mem _ hc))
    simp only [distortionLayer]
    rw [show (b-a)*h (P.probEvent {x | b ≤ X x}) + distortionLayer P h X b bs -
      ((b-a)*h (Q.probEvent {x | b ≤ X x}) + distortionLayer Q h X b bs) =
      (b-a)*(h (P.probEvent {x | b ≤ X x}) - h (Q.probEvent {x | b ≤ X x})) +
      (distortionLayer P h X b bs - distortionLayer Q h X b bs) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (level_gap_le P Q h X hD b)
      (sub_nonneg.mpr hab)) hr).trans_eq (by ring)

/-- Any common upper bound on the distorted event discrepancies bounds the
difference for every bounded loss; no smoothness of h is required. -/
theorem distortionRisk_gap_le (P Q : FinDist Ω) (h : ℝ → ℝ) (X : Ω → ℝ)
    {D : ℝ} (hD : ∀ A : Finset Ω, distortionEventGap P Q h A ≤ D) :
    |distortionRisk P h X - distortionRisk Q h X| ≤ D := by
  unfold distortionRisk
  have hs : (distortionLevels X).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hm (b : ℝ) (hb : b ∈ distortionLevels X) : 0 < b ∧ b < 1 :=
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hb)).2
  simpa using distortionLayer_gap P Q h X hD (distortionLevels X) 0 zero_le_one hs
    (fun b hb ↦ (hm b hb).1.le) (fun b hb ↦ (hm b hb).2.le)

/-- An indicator realizes its event's distorted probability exactly. -/
theorem distortionRisk_unitLoss (P : FinDist Ω) (h : ℝ → ℝ) (A : Finset Ω) :
    distortionRisk P h (unitLoss A) = h (by classical exact P.probEvent (A : Set Ω)) := by
  classical
  have hlevels : distortionLevels (unitLoss A) = [] := by
    unfold distortionLevels
    have hempty : ((Finset.univ.image (unitLoss A)).filter (fun t ↦ 0 < t ∧ t < 1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz',hpos,hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz'
      by_cases hx : x ∈ A <;> simp [unitLoss,hx] at hpos hlt
    rw [hempty, Finset.sort_empty]
  have hevent : {x | 1 ≤ unitLoss A x} = (A : Set Ω) := by
    ext x
    by_cases hx : x ∈ A <;> simp [unitLoss,hx]
  simp [distortionRisk,hlevels,distortionLayer,hevent]

/-- Sharp finite distortion comparison: the maximum over events is attained,
and is exactly the maximum over all unit-bounded loss functions. -/
theorem distortionRisk_gap_attained (P Q : FinDist Ω) (h : ℝ → ℝ) :
    ∃ A : Finset Ω, (∀ B : Finset Ω,
        distortionEventGap P Q h B ≤ distortionEventGap P Q h A) ∧
      (∀ X : Ω → ℝ, |distortionRisk P h X - distortionRisk Q h X| ≤
        distortionEventGap P Q h A) ∧
      (∀ x, unitLoss A x ∈ Set.Icc (0 : ℝ) 1) ∧
      |distortionRisk P h (unitLoss A) - distortionRisk Q h (unitLoss A)| =
        distortionEventGap P Q h A := by
  classical
  obtain ⟨A,_,hA⟩ := (Finset.univ : Finset (Finset Ω)).exists_max_image
    (distortionEventGap P Q h) ⟨∅,Finset.mem_univ _⟩
  have hmax (B : Finset Ω) := hA B (Finset.mem_univ B)
  refine ⟨A,hmax,fun X ↦ distortionRisk_gap_le P Q h X hmax,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A <;> simp [unitLoss,hx]
  · rw [distortionRisk_unitLoss,distortionRisk_unitLoss]
    rfl

/-- The elementary pointwise layer integral. -/
def pointLayer (x : ℝ) : ℝ → List ℝ → ℝ
  | a, [] => (1-a) * (if 1 ≤ x then 1 else 0)
  | a, b::bs => (b-a) * (if b ≤ x then 1 else 0) + pointLayer x b bs

private theorem pointLayer_eq (x : ℝ) (l : List ℝ) (a : ℝ) (ha : a ≤ 1)
    (hs : l.Pairwise (· ≤ ·)) (hlo : ∀ b ∈ l, a ≤ b) (hhi : ∀ b ∈ l, b ≤ 1)
    (hx : x ≤ a ∨ x = 1 ∨ x ∈ l) :
    pointLayer x a l = max 0 (x-a) := by
  induction l generalizing a with
  | nil =>
    simp only [List.not_mem_nil, or_false] at hx
    rcases hx with h | rfl
    · simp only [pointLayer,max_eq_left (sub_nonpos.mpr h)]
      by_cases h1 : 1 ≤ x
      · rw [ite_eq_left h1,mul_one]
        linarith
      · simp [h1]
    · simp [pointLayer,max_eq_right (sub_nonneg.mpr ha)]
  | cons b bs ih =>
    have hab := hlo b List.mem_cons_self
    have hb := hhi b List.mem_cons_self
    have hp := List.pairwise_cons.mp hs
    have hx' : x ≤ b ∨ x = 1 ∨ x ∈ bs := by
      rcases hx with h | h | h
      · exact Or.inl (h.trans hab)
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl le_rfl
        · exact Or.inr (Or.inr h)
    rw [pointLayer,ih b hb hp.2 hp.1 (fun c hc ↦ hhi c (List.mem_cons_of_mem _ hc)) hx']
    by_cases hbx : b ≤ x
    · rw [ite_eq_left hbx,mul_one,max_eq_right (sub_nonneg.mpr hbx),
        max_eq_right (sub_nonneg.mpr (hab.trans hbx))]
      ring
    · have hxa : x ≤ a := by
        rcases hx with h | h | h
        · exact h
        · exact (hbx (h.symm ▸ hb)).elim
        · rcases List.mem_cons.mp h with rfl | h
          · exact (hbx le_rfl).elim
          · exact (hbx (hp.1 _ h)).elim
      simp [hbx,max_eq_left (sub_nonpos.mpr (le_of_not_ge hbx)),
        max_eq_left (sub_nonpos.mpr hxa)]

private theorem distortionLayer_id (P : FinDist Ω) (X : Ω → ℝ) (l : List ℝ) (a : ℝ) :
    distortionLayer P id X a l = P.expect (fun x ↦ pointLayer (X x) a l) := by
  induction l generalizing a with
  | nil =>
    simp only [distortionLayer,pointLayer,id_eq,expect_eq_sum,probEvent_eq_sum_ite,smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Set.mem_ofPred_eq,pmf_eq_coe]
    by_cases h : 1 ≤ X x
    · simp [h]
      ring
    · simp [h]
  | cons b bs ih =>
    simp only [distortionLayer,pointLayer,id_eq,ih,expect_eq_sum,probEvent_eq_sum_ite,
      smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Set.mem_ofPred_eq,pmf_eq_coe]
    by_cases h : b ≤ X x
    · simp [h]
      ring
    · simp [h]

/-- Undistorted layer integration is ordinary expectation on the unit interval. -/
theorem distortionRisk_id (P : FinDist Ω) (X : Ω → ℝ)
    (hX : ∀ x, X x ∈ Set.Icc (0 : ℝ) 1) :
    distortionRisk P id X = P.expect X := by
  unfold distortionRisk
  rw [distortionLayer_id]
  apply congrArg P.expect
  funext x
  have hs : (distortionLevels X).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hm (b : ℝ) (hb : b ∈ distortionLevels X) : 0 < b ∧ b < 1 :=
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hb)).2
  have hx : X x ≤ 0 ∨ X x = 1 ∨ X x ∈ distortionLevels X := by
    by_cases h0 : X x ≤ 0
    · exact Or.inl h0
    by_cases h1 : X x = 1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ((Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ x),
          lt_of_not_ge h0, lt_of_le_of_ne (hX x).2 h1⟩)))
  rw [pointLayer_eq _ _ _ zero_le_one hs (fun b hb ↦ (hm b hb).1.le)
    (fun b hb ↦ (hm b hb).2.le) hx,sub_zero,max_eq_right (hX x).1]

/-- Agreement on all distorted level probabilities implies agreement of the
finite level-set integral. -/
theorem distortionRisk_congr_levels (P Q : FinDist Ω) (h k : ℝ → ℝ) (X : Ω → ℝ)
    (he : ∀ t, h (P.probEvent {x | t ≤ X x}) = k (Q.probEvent {x | t ≤ X x})) :
    distortionRisk P h X = distortionRisk Q k X := by
  have aux (l : List ℝ) (a : ℝ) :
      distortionLayer P h X a l = distortionLayer Q k X a l := by
    induction l generalizing a with
    | nil => simp only [distortionLayer,he]
    | cons b bs ih => simp only [distortionLayer,he,ih]
  exact aux _ _

end MathEconLib.Probability.FinDist
