/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Econometrics.WeakIVRadius
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Exact deterministic first-stage strength with a shared intercept

For fixed first-stage rows v and moment error radii R, this is a client of
`WeakIVRadius.candidateCompatible` at relaxation zero. Pair differences
eliminate the intercept. Positive stage differences give closed slope
intervals, while equal stage rows impose feasibility restrictions only.

A nonempty family of unequal-stage intervals has exact endpoints obtained
by finite extrema. Its feasible diameter is at most twice the smallest
normalized pair radius. An affine dataset attains this width, so it is a
sharp uniform statement over observations, not a claim of equality for
each dataset. If all first-stage rows agree, the slope is unrestricted
when the observations fit, and impossible otherwise.

This finite, deterministic specialization uses the existing weighted
interval model in #2075. Related: Tetsuya Kaji's #1747 general fixed-error
sensitivity sets and #1718 sampled-data projection, Victor H. Aguiar's
#1327 sensitivity bands. No inference, general linear duality, historical
novelty or separate probability/identification carrier is claimed.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Econometrics.WeakIVStrength

open MathEconLib.ForMathlib.WeightedIntervalRelaxation
open MathEconLibExamples.Econometrics.WeakIVRadius

variable {I : Type*}

/-- The existing candidate compatibility predicate at zero relaxation. -/
def compatible (m v R : I → ℝ) (β : ℝ) : Prop :=
  candidateCompatible m v R (fun _ => 0) β 0

/-- Exact pair constraints, before dividing by any stage difference. -/
theorem compatible_iff_pairs [Finite I] (m v R : I → ℝ) (β : ℝ) :
    compatible m v R β ↔
      ∀ i j, |m i - m j - β * (v i - v j)| ≤ R i + R j := by
  unfold compatible candidateCompatible
  rw [feasible_iff_pairs]
  simp only [le_refl, true_and, mul_zero, add_zero, candidateResidual]
  constructor <;> intro h i j
  · have hh := h i j
    rw [show m i - β * v i - (m j - β * v j) =
      m i - m j - β * (v i - v j) by ring] at hh
    exact hh
  · rw [show m i - β * v i - (m j - β * v j) =
      m i - m j - β * (v i - v j) by ring]
    exact h i j

/-- One orientation for each unequal-stage pair. -/
def orientedPairs [Fintype I] (v : I → ℝ) : Finset (I × I) := by
  classical
  exact Finset.univ.filter (fun p => v p.2 < v p.1)

@[simp] theorem mem_orientedPairs [Fintype I] (v : I → ℝ) (p : I × I) :
    p ∈ orientedPairs v ↔ v p.2 < v p.1 := by
  classical
  simp [orientedPairs]

/-- A finite nonconstant first stage has a positive oriented pair. -/
theorem orientedPairs_nonempty_iff [Fintype I] (v : I → ℝ) :
    (orientedPairs v).Nonempty ↔ ∃ i j, v i ≠ v j := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, ((mem_orientedPairs v p).mp hp).ne'⟩
  · rintro ⟨i, j, hij⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(j, i), (mem_orientedPairs v (j, i)).mpr h⟩
    · exact ⟨(i, j), (mem_orientedPairs v (i, j)).mpr h⟩

/-- Equal-stage restrictions cannot constrain the slope, but can exclude all slopes. -/
def equalStageFit (m v R : I → ℝ) : Prop :=
  ∀ i j, v i = v j → |m i - m j| ≤ R i + R j

/-- Lower endpoint for a pair with positive stage difference. -/
def pairLower (m v R : I → ℝ) (p : I × I) : ℝ :=
  (m p.1 - m p.2 - (R p.1 + R p.2)) / (v p.1 - v p.2)

/-- Upper endpoint for a pair with positive stage difference. -/
def pairUpper (m v R : I → ℝ) (p : I × I) : ℝ :=
  (m p.1 - m p.2 + (R p.1 + R p.2)) / (v p.1 - v p.2)

/-- Half-width of an oriented pair's slope interval. -/
def pairHalfWidth (v R : I → ℝ) (p : I × I) : ℝ :=
  (R p.1 + R p.2) / (v p.1 - v p.2)

theorem oriented_pair_iff (m v R : I → ℝ) (β : ℝ) (p : I × I)
    (hp : v p.2 < v p.1) :
    |m p.1 - m p.2 - β * (v p.1 - v p.2)| ≤ R p.1 + R p.2 ↔
      pairLower m v R p ≤ β ∧ β ≤ pairUpper m v R p := by
  rw [abs_le, pairLower, pairUpper, div_le_iff₀ (sub_pos.mpr hp),
    le_div_iff₀ (sub_pos.mpr hp)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Full compatibility reduces to equal-stage fit and intervals from the oriented pairs. -/
theorem compatible_iff_oriented [Fintype I] (m v R : I → ℝ) (β : ℝ) :
    compatible m v R β ↔ equalStageFit m v R ∧
      ∀ p ∈ orientedPairs v, pairLower m v R p ≤ β ∧ β ≤ pairUpper m v R p := by
  rw [compatible_iff_pairs]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      simpa only [hij, sub_self, mul_zero, sub_zero] using h i j
    · intro p hp
      exact (oriented_pair_iff m v R β p ((mem_orientedPairs v p).mp hp)).mp
        (h p.1 p.2)
  · rintro ⟨heq, h⟩ i j
    rcases lt_trichotomy (v j) (v i) with hji | hji | hji
    · exact (oriented_pair_iff m v R β (i, j) hji).mpr
        (h (i, j) ((mem_orientedPairs v (i, j)).mpr hji))
    · simpa only [hji, sub_self, mul_zero, sub_zero] using heq i j hji.symm
    · have hr := (oriented_pair_iff m v R β (j, i) hji).mpr
        (h (j, i) ((mem_orientedPairs v (j, i)).mpr hji))
      rw [show m i - m j - β * (v i - v j) =
        -(m j - m i - β * (v j - v i)) by ring, abs_neg, add_comm (R i)]
      exact hr

/-- Largest lower endpoint and smallest upper endpoint are attained finite extrema. -/
def lower [Fintype I] (m v R : I → ℝ) (h : (orientedPairs v).Nonempty) : ℝ :=
  (orientedPairs v).sup' h (pairLower m v R)

/-- Upper endpoint of the intersection, possibly below its lower endpoint. -/
def upper [Fintype I] (m v R : I → ℝ) (h : (orientedPairs v).Nonempty) : ℝ :=
  (orientedPairs v).inf' h (pairUpper m v R)

/-- Sharp uniform half-width over all compatible datasets with the same stage and radii. -/
def halfWidth [Fintype I] (v R : I → ℝ) (h : (orientedPairs v).Nonempty) : ℝ :=
  (orientedPairs v).inf' h (pairHalfWidth v R)

/-- Closed candidate interval, with equal-stage fit explicitly separate. -/
theorem compatible_iff_interval [Fintype I] (m v R : I → ℝ)
    (h : (orientedPairs v).Nonempty) (β : ℝ) :
    compatible m v R β ↔ equalStageFit m v R ∧
      lower m v R h ≤ β ∧ β ≤ upper m v R h := by
  rw [compatible_iff_oriented, lower, upper, Finset.sup'_le_iff, Finset.le_inf'_iff]
  constructor
  · rintro ⟨heq, hp⟩
    exact ⟨heq, fun p hm => (hp p hm).1, fun p hm => (hp p hm).2⟩
  · rintro ⟨heq, hlo, hup⟩
    exact ⟨heq, fun p hm => ⟨hlo p hm, hup p hm⟩⟩

/-- Nonempty feasible intervals require both equal-stage fit and ordered endpoints. -/
theorem exists_compatible_iff [Fintype I] (m v R : I → ℝ)
    (h : (orientedPairs v).Nonempty) :
    (∃ β, compatible m v R β) ↔ equalStageFit m v R ∧ lower m v R h ≤ upper m v R h := by
  constructor
  · rintro ⟨β, hb⟩
    obtain ⟨heq, hl, hu⟩ := (compatible_iff_interval m v R h β).mp hb
    exact ⟨heq, hl.trans hu⟩
  · rintro ⟨heq, hle⟩
    exact ⟨lower m v R h, (compatible_iff_interval m v R h _).mpr ⟨heq, le_rfl, hle⟩⟩

theorem compatible_set_eq_Icc [Fintype I] (m v R : I → ℝ)
    (h : (orientedPairs v).Nonempty) (heq : equalStageFit m v R) :
    {β | compatible m v R β} = Set.Icc (lower m v R h) (upper m v R h) := by
  ext β
  simpa only [Set.mem_ofPred_eq, Set.mem_Icc, heq, true_and] using
    (compatible_iff_interval m v R h β)

theorem halfWidth_nonneg [Fintype I] (v R : I → ℝ) (h : (orientedPairs v).Nonempty)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ halfWidth v R h := by
  unfold halfWidth
  apply Finset.le_inf'
  intro p hp
  exact div_nonneg (add_nonneg (hR p.1) (hR p.2))
    (sub_pos.mpr ((mem_orientedPairs v p).mp hp)).le

theorem halfWidth_le_pair [Fintype I] (v R : I → ℝ) (h : (orientedPairs v).Nonempty)
    {p : I × I} (hp : p ∈ orientedPairs v) :
    halfWidth v R h ≤ pairHalfWidth v R p := by
  exact Finset.inf'_le (pairHalfWidth v R) hp

theorem exists_pair_halfWidth [Fintype I] (v R : I → ℝ) (h : (orientedPairs v).Nonempty) :
    ∃ p ∈ orientedPairs v, halfWidth v R h = pairHalfWidth v R p :=
  Finset.exists_mem_eq_inf' h (pairHalfWidth v R)

theorem pair_width (m v R : I → ℝ) (p : I × I) :
    pairUpper m v R p - pairLower m v R p = 2 * pairHalfWidth v R p := by
  unfold pairUpper pairLower pairHalfWidth
  ring

/-- All feasible slopes lie within the sharp diameter bound, regardless of data fit location. -/
theorem compatible_width [Fintype I] (m v R : I → ℝ) (h : (orientedPairs v).Nonempty)
    {β γ : ℝ} (hb : compatible m v R β) (hg : compatible m v R γ) :
    |γ - β| ≤ 2 * halfWidth v R h := by
  obtain ⟨p, hp, hw⟩ := exists_pair_halfWidth v R h
  have hβ := ((compatible_iff_oriented m v R β).mp hb).2 p hp
  have hγ := ((compatible_iff_oriented m v R γ).mp hg).2 p hp
  rw [hw, ← pair_width m v R p, abs_le]
  exact ⟨by linarith [hβ.2, hγ.1], by linarith [hβ.1, hγ.2]⟩

theorem endpoint_width [Fintype I] (m v R : I → ℝ) (h : (orientedPairs v).Nonempty)
    (heq : equalStageFit m v R) (hle : lower m v R h ≤ upper m v R h) :
    upper m v R h - lower m v R h ≤ 2 * halfWidth v R h := by
  have hl := (compatible_iff_interval m v R h _).mpr ⟨heq, le_rfl, hle⟩
  have hu := (compatible_iff_interval m v R h _).mpr ⟨heq, hle, le_rfl⟩
  have hw := compatible_width m v R h hl hu
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hw
  exact hw

private theorem affine_pairLower (v R : I → ℝ) (c b : ℝ) (p : I × I)
    (hp : v p.2 < v p.1) :
    pairLower (fun i => c + b * v i) v R p = b - pairHalfWidth v R p := by
  unfold pairLower pairHalfWidth
  rw [show c + b * v p.1 - (c + b * v p.2) - (R p.1 + R p.2) =
    b * (v p.1 - v p.2) - (R p.1 + R p.2) by ring,
    sub_div, mul_div_cancel_right₀ _ (sub_pos.mpr hp).ne']

private theorem affine_pairUpper (v R : I → ℝ) (c b : ℝ) (p : I × I)
    (hp : v p.2 < v p.1) :
    pairUpper (fun i => c + b * v i) v R p = b + pairHalfWidth v R p := by
  unfold pairUpper pairHalfWidth
  rw [show c + b * v p.1 - (c + b * v p.2) + (R p.1 + R p.2) =
    b * (v p.1 - v p.2) + (R p.1 + R p.2) by ring,
    add_div, mul_div_cancel_right₀ _ (sub_pos.mpr hp).ne']

/-- The affine dataset attains both sides of the uniform width certificate. -/
theorem affine_compatible_iff [Fintype I] (v R : I → ℝ) (h : (orientedPairs v).Nonempty)
    (hR : ∀ i, 0 ≤ R i) (c b β : ℝ) :
    compatible (fun i => c + b * v i) v R β ↔
      b - halfWidth v R h ≤ β ∧ β ≤ b + halfWidth v R h := by
  rw [compatible_iff_oriented]
  constructor
  · intro hc
    obtain ⟨p, hp, hw⟩ := exists_pair_halfWidth v R h
    have hh := hc.2 p hp
    have hpos := (mem_orientedPairs v p).mp hp
    rw [affine_pairLower v R c b p hpos, affine_pairUpper v R c b p hpos, ← hw] at hh
    exact hh
  · rintro ⟨hl, hu⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      change |c + b * v i - (c + b * v j)| ≤ R i + R j
      rw [hij, sub_self, abs_zero]
      exact add_nonneg (hR i) (hR j)
    · intro p hp
      have hpos := (mem_orientedPairs v p).mp hp
      rw [affine_pairLower v R c b p hpos, affine_pairUpper v R c b p hpos]
      have hw := halfWidth_le_pair v R h hp
      exact ⟨by linarith, by linarith⟩

/-- The width 2W is attained by a physically consistent affine dataset. -/
theorem affine_width_attained [Fintype I] (v R : I → ℝ) (h : (orientedPairs v).Nonempty)
    (hR : ∀ i, 0 ≤ R i) (c b : ℝ) :
    ∃ β γ, compatible (fun i => c + b * v i) v R β ∧
      compatible (fun i => c + b * v i) v R γ ∧ |γ - β| = 2 * halfWidth v R h := by
  have hw := halfWidth_nonneg v R h hR
  refine ⟨b - halfWidth v R h, b + halfWidth v R h,
    (affine_compatible_iff v R h hR c b _).mpr ⟨le_rfl, by linarith⟩,
    (affine_compatible_iff v R h hR c b _).mpr ⟨by linarith, le_rfl⟩, ?_⟩
  rw [show b + halfWidth v R h - (b - halfWidth v R h) =
    2 * halfWidth v R h by ring, abs_of_nonneg (mul_nonneg (by norm_num) hw)]

/-- The midpoint of a nonempty feasible interval estimates every compatible slope
within the uniform half-width. -/
theorem midpoint_error_le [Fintype I] (m v R : I → ℝ)
    (h : (orientedPairs v).Nonempty) {β : ℝ} (hb : compatible m v R β) :
    |(lower m v R h + upper m v R h) / 2 - β| ≤ halfWidth v R h := by
  obtain ⟨heq, hl, hu⟩ := (compatible_iff_interval m v R h β).mp hb
  have hw := endpoint_width m v R h heq (hl.trans hu)
  apply abs_le.mpr
  exact ⟨by linarith, by linarith⟩

/-- At an affine dataset, no single estimate has uniform error strictly less
than the sharp half-width. The endpoint slopes are both compatible. -/
theorem affine_estimator_lower [Fintype I] (v R : I → ℝ)
    (h : (orientedPairs v).Nonempty) (hR : ∀ i, 0 ≤ R i) (c b estimate : ℝ) :
    ∃ β, compatible (fun i => c + b * v i) v R β ∧
      halfWidth v R h ≤ |estimate - β| := by
  have hw := halfWidth_nonneg v R h hR
  by_cases hk : halfWidth v R h ≤ |estimate - (b - halfWidth v R h)|
  · exact ⟨b - halfWidth v R h,
      (affine_compatible_iff v R h hR c b _).mpr ⟨le_rfl, by linarith⟩, hk⟩
  · have hh : halfWidth v R h ≤ |estimate - (b + halfWidth v R h)| := by
      by_contra! hn
      have hleft := (abs_lt.mp (lt_of_not_ge hk)).2
      have hright := (abs_lt.mp hn).1
      linarith
    exact ⟨b + halfWidth v R h,
      (affine_compatible_iff v R h hR c b _).mpr ⟨by linarith, le_rfl⟩, hh⟩

/-- Translation of first-stage rows changes only the nuisance intercept; rescaling
the rows by t changes the compatible effect to tβ, with no nonzero assumption needed
for this forward preimage identity. Invert it when t ≠ 0. -/
theorem stage_affine_compatible [Finite I] (m v R : I → ℝ) (a t β : ℝ) :
    compatible m (fun i => a + t * v i) R β ↔ compatible m v R (t * β) := by
  rw [compatible_iff_pairs, compatible_iff_pairs]
  constructor <;> intro h i j
  · have hh := h i j
    rw [show m i - m j - β * (a + t * v i - (a + t * v j)) =
      m i - m j - t * β * (v i - v j) by ring] at hh
    exact hh
  · rw [show m i - m j - β * (a + t * v i - (a + t * v j)) =
      m i - m j - t * β * (v i - v j) by ring]
    exact h i j

theorem constant_stage_iff [Finite I] (m v R : I → ℝ) (hv : ∀ i j, v i = v j) (β : ℝ) :
    compatible m v R β ↔ equalStageFit m v R := by
  rw [compatible_iff_pairs]
  constructor
  · intro h i j hij
    simpa only [hij, sub_self, mul_zero, sub_zero] using h i j
  · intro h i j
    simpa only [hv i j, sub_self, mul_zero, sub_zero] using h i j (hv i j)

theorem constant_stage_set [Finite I] (m v R : I → ℝ) (hv : ∀ i j, v i = v j) :
    {β | compatible m v R β} =
      @ite (Set ℝ) (equalStageFit m v R) (Classical.propDecidable _) Set.univ ∅ := by
  classical
  by_cases h : equalStageFit m v R
  · ext β
    simp [h, constant_stage_iff m v R hv]
  · ext β
    simp [h, constant_stage_iff m v R hv]

/-- For nonzero stage scale, the new slope set is exactly the old slope set
divided by that scale (including negative scale). -/
theorem stage_affine_set_eq_image [Finite I] (m v R : I → ℝ) (a t : ℝ) (ht : t ≠ 0) :
    {β | compatible m (fun i => a + t * v i) R β} =
      (fun γ : ℝ => γ / t) '' {γ | compatible m v R γ} := by
  ext β
  constructor
  · intro hb
    change compatible m (fun i => a + t * v i) R β at hb
    refine ⟨t * β, (stage_affine_compatible m v R a t β).mp hb, ?_⟩
    change t * β / t = β
    rw [mul_comm t β, mul_div_cancel_right₀ _ ht]
  · rintro ⟨γ, hγ, rfl⟩
    apply (stage_affine_compatible m v R a t (γ / t)).mpr
    rw [mul_comm t, div_mul_cancel₀ _ ht]
    exact hγ

/-- Exact moments and a nonconstant stage allow at most one compatible slope. -/
theorem zero_radii_unique [Fintype I] (m v : I → ℝ) (h : (orientedPairs v).Nonempty)
    {β γ : ℝ} (hb : compatible m v (fun _ => 0) β)
    (hg : compatible m v (fun _ => 0) γ) : β = γ := by
  obtain ⟨p, hp, hw⟩ := exists_pair_halfWidth v (fun _ => 0) h
  have hd := compatible_width m v (fun _ => 0) h hb hg
  rw [hw] at hd
  simp only [pairHalfWidth, add_zero, zero_div, mul_zero] at hd
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))).symm

/-- Three-stage data for which the observed diameter is strictly smaller
than the sharp uniform diameter. -/
def exampleStage (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 else 3

def exampleMoment (i : Fin 3) : ℝ := if i = 1 then 1 else 0

theorem nonaffine_control (β : ℝ) :
    compatible exampleMoment exampleStage (fun _ => 1) β ↔
      -(2 / 3 : ℝ) ≤ β ∧ β ≤ 1 / 2 := by
  rw [compatible_iff_pairs]
  constructor
  · intro h
    have h20 := abs_le.mp (h (2 : Fin 3) 0)
    have h21 := abs_le.mp (h (2 : Fin 3) 1)
    norm_num [exampleStage, exampleMoment] at h20 h21
    exact ⟨by linarith [h20.2], by linarith [h21.1]⟩
  · rintro ⟨hl, hu⟩ i j
    fin_cases i <;> fin_cases j <;> apply abs_le.mpr <;> constructor <;>
      norm_num [exampleStage, exampleMoment] <;> linarith

end MathEconLibExamples.Econometrics.WeakIVStrength
