/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Recovering a marginal response with an unknown intercept and bad observations

A scalar linear response is recorded at known settings. Each genuine recording has its own
absolute error budget. Up to `k` responses may be arbitrary, with their positions unknown.
We characterize the slopes that fit one record, the pairs of slopes that can generate the
same record, and the exact uniform precision achievable by *any* scalar estimator.

The estimator is allowed to report a center outside the set of compatible slopes. There is
no probability law, independence premise, or requirement that the estimator be linear.
-/

@[expose] public section

namespace RobustSlope

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {x e y : ι → ℝ} {u v R : ℝ} {k : ℕ} {S : Set ℝ}

/-- The inlier observations admit one common intercept. The exceptional set may depend on
the proposed explanation. -/
def Fits (x e : ι → ℝ) (k : ℕ) (y : ι → ℝ) (u : ℝ) : Prop :=
  ∃ U : Finset ι, U.card ≤ k ∧ ∃ b : ℝ, ∀ i ∉ U, |y i - (b + x i * u)| ≤ e i

/-- A single data-only rule achieves absolute error at most `R` on the slope class `S`. -/
def CanEstimate (x e : ι → ℝ) (k : ℕ) (S : Set ℝ) (R : ℝ) : Prop :=
  ∃ f : (ι → ℝ) → ℝ, ∀ y u, u ∈ S → Fits x e k y u → |f y - u| ≤ R

/-- Every pair of exceptional sets leaves a contrast precise enough to certify the radius. -/
def HasContrast (x e : ι → ℝ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ U V : Finset ι, U.card ≤ k → V.card ≤ k →
    ∃ i j, i ∉ U ∪ V ∧ j ∉ U ∪ V ∧ x i < x j ∧ e i + e j ≤ R * (x j - x i)

omit [Fintype ι] [DecidableEq ι] in
private theorem common_point {α : Type*} (l h : α → ℝ)
    (hcross : ∀ i j, l i ≤ h j) : ∃ b, ∀ i, l i ≤ b ∧ b ≤ h i := by
  refine ⟨sSup (Set.range l), fun i => ?_⟩
  have hub : ∀ t ∈ Set.range l, t ≤ h i := by
    rintro _ ⟨j, rfl⟩
    exact hcross j i
  exact ⟨le_csSup ⟨h i, hub⟩ (Set.mem_range_self i),
    csSup_le ⟨l i, Set.mem_range_self i⟩ hub⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Eliminate the nuisance intercept exactly, including the empty inlier case. -/
theorem fits_iff :
    Fits x e k y u ↔ ∃ U : Finset ι, U.card ≤ k ∧
      ∀ i ∉ U, ∀ j ∉ U, y j - y i - (x j - x i) * u ≤ e i + e j := by
  constructor
  · rintro ⟨U, hU, b, hb⟩
    refine ⟨U, hU, fun i hi j hj => ?_⟩
    linarith [(abs_le.mp (hb i hi)).1, (abs_le.mp (hb j hj)).2]
  · rintro ⟨U, hU, hc⟩
    obtain ⟨b, hb⟩ := common_point
      (fun i : {i // i ∉ U} => y i - x i * u - e i)
      (fun i => y i + e i - x i * u)
      (fun j i => by linarith [hc i i.property j j.property])
    refine ⟨U, hU, b, fun i hi => ?_⟩
    have ⟨hl, hr⟩ := hb ⟨i, hi⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype ι] in
/-- Two slopes can yield the same observed vector exactly when the contrasts on the
shared inliers permit their separation. The reverse direction constructs the vector. -/
theorem collision_iff (he : ∀ i, 0 ≤ e i) :
    (∃ y, Fits x e k y u ∧ Fits x e k y v) ↔
      ∃ U V : Finset ι, U.card ≤ k ∧ V.card ≤ k ∧ ∀ i ∉ U ∪ V, ∀ j ∉ U ∪ V,
        (u - v) * (x j - x i) ≤ 2 * (e i + e j) := by
  constructor
  · rintro ⟨y, hu, hv⟩
    obtain ⟨U, hU, h⟩ := fits_iff.mp hu
    obtain ⟨V, hV, g⟩ := fits_iff.mp hv
    refine ⟨U, V, hU, hV, fun i hi j hj => ?_⟩
    simp only [Finset.mem_union, not_or] at hi hj
    linarith [h j hj.1 i hi.1, g i hi.2 j hj.2]
  · rintro ⟨U, V, hU, hV, hc⟩
    obtain ⟨b, hb⟩ := common_point
      (fun i : {i // i ∉ U ∪ V} => (u - v) * x i - 2 * e i)
      (fun i => (u - v) * x i + 2 * e i)
      (fun j i => by linarith [hc i i.property j j.property])
    let z := fun i => if i ∈ U then b + x i * v else if i ∈ V then x i * u
      else (x i * u + (b + x i * v)) / 2
    refine ⟨z, ⟨U, hU, 0, fun i hi => ?_⟩, ⟨V, hV, b, fun i hi => ?_⟩⟩
    · by_cases hj : i ∈ V
      · simpa [z, hi, hj] using he i
      have ⟨hl, hr⟩ := hb ⟨i, by simp [hi, hj]⟩
      simp only [z, ite_eq_right hi, ite_eq_right hj, zero_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · by_cases hj : i ∈ U
      · simpa [z, hj] using he i
      have ⟨hl, hr⟩ := hb ⟨i, by simp [hi, hj]⟩
      simp only [z, ite_eq_right hi, ite_eq_right hj]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A scalar decision rule with the stated radius exists iff every data fiber has
diameter at most twice that radius. No compactness of the fiber is necessary. -/
theorem canEstimate_iff_diameter :
    CanEstimate x e k S R ↔
      ∀ y u v, u ∈ S → v ∈ S → Fits x e k y u → Fits x e k y v → u - v ≤ 2 * R := by
  constructor
  · rintro ⟨f, hf⟩ y u v hu hv hy hz
    linarith [(abs_le.mp (hf y u hu hy)).1, (abs_le.mp (hf y v hv hz)).2]
  · intro h
    have point (y : ι → ℝ) : ∃ a : ℝ, ∀ u ∈ S, Fits x e k y u → |a - u| ≤ R := by
      obtain ⟨a, ha⟩ := common_point
        (fun u : {u // u ∈ S ∧ Fits x e k y u} => u.val - R)
        (fun u => u.val + R)
        (fun u v => by
          linarith [h y u v u.property.1 v.property.1 u.property.2 v.property.2])
      refine ⟨a, fun u hu hy => ?_⟩
      have ⟨hl, hr⟩ := ha ⟨u, hu, hy⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨fun y => (point y).choose, fun y => (point y).choose_spec⟩

omit [Fintype ι] in
/-- A surviving contrast suffices on any slope class. -/
theorem HasContrast.canEstimate (h : HasContrast x e k R) : CanEstimate x e k S R := by
  apply canEstimate_iff_diameter.mpr
  intro y u v _ _ hu hv
  obtain ⟨U, hU, a⟩ := fits_iff.mp hu
  obtain ⟨V, hV, b⟩ := fits_iff.mp hv
  obtain ⟨i, j, hi, hj, hij, hc⟩ := h U V hU hV
  simp only [Finset.mem_union, not_or] at hi hj
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hij)
  linarith [a j hj.1 i hi.1, b i hi.2 j hj.2]

/-- If no pair certifies the requested precision, a slightly larger gap still passes
every contrast test. Finiteness is used only to take the smallest positive-pair bound. -/
private theorem gap_of_no_contrast (he : ∀ i, 0 ≤ e i) (hR : 0 ≤ R)
    (U V : Finset ι)
    (h : ¬ ∃ i j, i ∉ U ∪ V ∧ j ∉ U ∪ V ∧ x i < x j ∧ e i + e j ≤ R * (x j - x i)) :
    ∃ z, 2 * R < z ∧ ∀ i ∉ U ∪ V, ∀ j ∉ U ∪ V, (x j - x i) * z ≤ 2 * (e i + e j) := by
  classical
  let P := Finset.univ.filter fun p : ι × ι =>
    p.1 ∉ U ∪ V ∧ p.2 ∉ U ∪ V ∧ x p.1 < x p.2
  let lim := fun p : ι × ι => 2 * (e p.1 + e p.2) / (x p.2 - x p.1)
  obtain ⟨z, hz, hmin⟩ : ∃ z, 2 * R < z ∧ ∀ p ∈ P, z ≤ lim p := by
    by_cases hp : P.Nonempty
    · obtain ⟨p, hmem, hm⟩ := Finset.exists_min_image P lim hp
      obtain ⟨hi, hj, hlt⟩ := (Finset.mem_filter.mp hmem).2
      have hgt : R * (x p.2 - x p.1) < e p.1 + e p.2 :=
        lt_of_not_ge fun hle => h ⟨p.1, p.2, hi, hj, hlt, hle⟩
      exact ⟨lim p, (lt_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith), hm⟩
    · exact ⟨2 * R + 1, by linarith, fun p hmem => (hp ⟨p, hmem⟩).elim⟩
  refine ⟨z, hz, fun i hi j hj => ?_⟩
  rcases lt_or_ge (x i) (x j) with hij | hij
  · have hmem : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, hij⟩
    rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hij)).mp (hmin (i, j) hmem)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hij) (by linarith)).trans
      (mul_nonneg (by norm_num) (add_nonneg (he i) (he j)))

/-- On a slope class containing an interval longer than twice the radius, the contrast
certificate is necessary even for nonlinear estimators. -/
theorem canEstimate_iff_hasContrast (he : ∀ i, 0 ≤ e i) (hR : 0 ≤ R)
    {a b : ℝ} (hab : 2 * R < b - a) (hS : Set.Icc a b ⊆ S) :
    CanEstimate x e k S R ↔ HasContrast x e k R := by
  refine ⟨fun h => ?_, fun h => h.canEstimate⟩
  intro U V hU hV
  by_contra hbad
  obtain ⟨z, hz, hp⟩ := gap_of_no_contrast he hR U V hbad
  let d := min z (b - a)
  have hd : 2 * R < d := lt_min hz hab
  have hd' : d ≤ b - a := min_le_right _ _
  have hd0 : 0 ≤ d := by linarith
  have hc : ∃ y, Fits x e k y (a + d) ∧ Fits x e k y a := by
    refine (collision_iff he).mpr ⟨U, V, hU, hV, fun i hi j hj => ?_⟩
    rw [add_sub_cancel_left, mul_comm]
    rcases le_total (x i) (x j) with hij | hij
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hij)).trans
        (hp i hi j hj)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hij) hd0).trans
        (mul_nonneg (by norm_num) (add_nonneg (he i) (he j)))
  obtain ⟨y, hu, hv⟩ := hc
  have h1 : a + d ∈ S := hS ⟨by linarith, by linarith⟩
  have h2 : a ∈ S := hS ⟨le_rfl, by linarith⟩
  linarith [canEstimate_iff_diameter.mp h y _ _ h1 h2 hu hv]

/-- Exact uniform error certificate with no prior bound on the slope. -/
theorem canEstimate_univ_iff (he : ∀ i, 0 ≤ e i) (hR : 0 ≤ R) :
    CanEstimate x e k Set.univ R ↔ HasContrast x e k R :=
  canEstimate_iff_hasContrast he hR (a := 0) (b := 2 * R + 1) (by linarith)
    (Set.subset_univ _)

/-- When the slope is positive and capped, either the cap itself or a contrast
suffices. At equality the constant estimator already works. -/
theorem canEstimate_Ioc_iff (he : ∀ i, 0 ≤ e i) (hR : 0 ≤ R) {C : ℝ} :
    CanEstimate x e k (Set.Ioc 0 C) R ↔ C ≤ 2 * R ∨ HasContrast x e k R := by
  rcases le_or_gt C (2 * R) with hc | hc
  · refine ⟨fun _ => Or.inl hc, fun _ => ⟨fun _ => C / 2, ?_⟩⟩
    rintro y u ⟨h1, h2⟩ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [or_iff_right (not_le.mpr hc)]
    apply canEstimate_iff_hasContrast he hR (a := (C - 2 * R) / 2) (b := C) (by linarith)
    rintro t ⟨hl, hr⟩
    exact ⟨by linarith, hr⟩

end RobustSlope
