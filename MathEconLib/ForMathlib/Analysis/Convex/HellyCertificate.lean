/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega

/-!
# Small scalar endpoint certificates for finite convex families

Helly's theorem controls the number of constraints required to certify a
scalar bound. Inserting the strict violating halfspace forces that set to
occur in an infeasibility certificate, provided the original family is
feasible. Therefore only d original constraints are needed for each
finite endpoint, where d is the dimension of the ambient space.

Motivated by Tetsuya Kaji's linear-sensitivity PR #1747 and invitation in
comment 8295017625. This independent generic theorem does not depend on or
alter his identification API. Classical source: Helly (1923).
-/

public section

namespace MathEconLib.ConvexCertificate

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

open Set

/-- A finite infeasibility witness needs at most dimension plus one original
constraints. This is the contrapositive of the native Helly theorem. -/
theorem infeasible_certificate {F : ι → Set E} {s : Finset ι}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (h : ¬ (⋂ i ∈ s, F i).Nonempty) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ E + 1 ∧ ¬ (⋂ i ∈ t, F i).Nonempty := by
  classical
  by_contra hn
  apply h
  apply Convex.helly_theorem' hc
  intro t ht hcard
  by_contra hempty
  exact hn ⟨t, ht, hcard, hempty⟩

/-- To exclude one extra convex set from a feasible family, at most dimension
many original constraints suffice. The extra set consumes one Helly slot. -/
theorem avoid_certificate {F : ι → Set E} {s : Finset ι} {B : Set E}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (hB : Convex ℝ B)
    (hfeas : (⋂ i ∈ s, F i).Nonempty)
    (hbad : ¬ ((⋂ i ∈ s, F i) ∩ B).Nonempty) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ E ∧ ¬ ((⋂ i ∈ t, F i) ∩ B).Nonempty := by
  classical
  let S : Finset (Option ι) := insert none (s.image some)
  let G : Option ι → Set E
    | none => B
    | some i => F i
  have project (i : ι) (hi : some i ∈ S) : i ∈ s := by
    change some i ∈ insert none (s.image some) at hi
    rcases Finset.mem_insert.mp hi with he | hi
    · cases he
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      exact Option.some.inj he ▸ hj
  have embed (i : ι) (hi : i ∈ s) : some i ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)
  have hnoneS : none ∈ S := Finset.mem_insert_self _ _
  have hconv : ∀ i ∈ S, Convex ℝ (G i) := by
    intro i hi
    cases i with
    | none => exact hB
    | some i => exact hc i (project i hi)
  have hemp : ¬ (⋂ i ∈ S, G i).Nonempty := by
    rintro ⟨x, hx⟩
    apply hbad
    refine ⟨x, ?_, ?_⟩
    · simp only [Set.mem_iInter] at hx ⊢
      exact fun i hi => hx (some i) (embed i hi)
    · simp only [Set.mem_iInter] at hx
      exact hx none hnoneS
  obtain ⟨I, hI, hcard, hIempty⟩ := infeasible_certificate hconv hemp
  have hnone : none ∈ I := by
    by_contra hn
    obtain ⟨x, hx⟩ := hfeas
    apply hIempty
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    cases i with
    | none => exact (hn hi).elim
    | some i => exact hx i (project i (hI hi))
  let t := s.filter fun i => some i ∈ I
  have ht : t ⊆ s := Finset.filter_subset _ _
  have himage : t.image some ⊆ I.erase none := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_erase.mpr ⟨by simp, (Finset.mem_filter.mp hj).2⟩
  have hinj : Function.Injective (some : ι → Option ι) :=
    fun _ _ h => Option.some.inj h
  have hsmall := Finset.card_le_card himage
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hnone] at hsmall
  refine ⟨t, ht, by omega, ?_⟩
  rintro ⟨x, hx, hxB⟩
  apply hIempty
  refine ⟨x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  intro i hi
  cases i with
  | none => exact hxB
  | some i => exact hx i (Finset.mem_filter.mpr ⟨project i (hI hi), hi⟩)

/-- A feasible family with a finite scalar upper bound has a certificate
using at most dimension many constraints. Attainment is not necessary
for the validity of the bound. -/
theorem upper_bound_certificate {F : ι → Set E} {s : Finset ι}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (L : E →ₗ[ℝ] ℝ) (u : ℝ)
    (hfeas : (⋂ i ∈ s, F i).Nonempty)
    (hu : ∀ x ∈ (⋂ i ∈ s, F i), L x ≤ u) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ E ∧
      ∀ x ∈ (⋂ i ∈ t, F i), L x ≤ u := by
  have hB : Convex ℝ (L ⁻¹' Ioi u) := (convex_Ioi (𝕜 := ℝ) u).linear_preimage L
  have hbad : ¬ ((⋂ i ∈ s, F i) ∩ L ⁻¹' Ioi u).Nonempty := by
    rintro ⟨x, hx, hlt⟩
    exact (not_lt_of_ge (hu x hx)) hlt
  obtain ⟨t, ht, hcard, havoid⟩ := avoid_certificate hc hB hfeas hbad
  refine ⟨t, ht, hcard, fun x hx => ?_⟩
  by_contra hn
  exact havoid ⟨x, hx, lt_of_not_ge hn⟩

/-- The corresponding lower-bound certificate. -/
theorem lower_bound_certificate {F : ι → Set E} {s : Finset ι}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (L : E →ₗ[ℝ] ℝ) (l : ℝ)
    (hfeas : (⋂ i ∈ s, F i).Nonempty)
    (hl : ∀ x ∈ (⋂ i ∈ s, F i), l ≤ L x) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ E ∧
      ∀ x ∈ (⋂ i ∈ t, F i), l ≤ L x := by
  have hB : Convex ℝ (L ⁻¹' Iio l) := (convex_Iio (𝕜 := ℝ) l).linear_preimage L
  have hbad : ¬ ((⋂ i ∈ s, F i) ∩ L ⁻¹' Iio l).Nonempty := by
    rintro ⟨x, hx, hlt⟩
    exact (not_lt_of_ge (hl x hx)) hlt
  obtain ⟨t, ht, hcard, havoid⟩ := avoid_certificate hc hB hfeas hbad
  refine ⟨t, ht, hcard, fun x hx => ?_⟩
  by_contra hn
  exact havoid ⟨x, hx, lt_of_not_ge hn⟩

omit [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] in
private theorem mem_subfamily {F : ι → Set E} {s t : Finset ι}
    (ht : t ⊆ s) {x : E} (hx : x ∈ (⋂ i ∈ s, F i)) :
    x ∈ (⋂ i ∈ t, F i) := by
  simp only [Set.mem_iInter] at hx ⊢
  exact fun i hi => hx i (ht hi)

/-- If both scalar extrema are attained, at most twice the dimension
constraints retain the endpoints and their validity. This certifies a
single scalar projection, not the joint image of several targets. -/
theorem attained_endpoints_certificate {F : ι → Set E} {s : Finset ι}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (L : E →ₗ[ℝ] ℝ)
    (xmin xmax : E) (hmin : xmin ∈ (⋂ i ∈ s, F i)) (hmax : xmax ∈ (⋂ i ∈ s, F i))
    (hb : ∀ x ∈ (⋂ i ∈ s, F i), L xmin ≤ L x ∧ L x ≤ L xmax) :
    ∃ t ⊆ s, t.card ≤ 2 * Module.finrank ℝ E ∧
      xmin ∈ (⋂ i ∈ t, F i) ∧ xmax ∈ (⋂ i ∈ t, F i) ∧
      ∀ x ∈ (⋂ i ∈ t, F i), L xmin ≤ L x ∧ L x ≤ L xmax := by
  classical
  obtain ⟨lo, hlo, hloCard, hloBound⟩ := lower_bound_certificate hc L (L xmin)
    ⟨xmin, hmin⟩ (fun x hx => (hb x hx).1)
  obtain ⟨hi, hhi, hhiCard, hhiBound⟩ := upper_bound_certificate hc L (L xmax)
    ⟨xmin, hmin⟩ (fun x hx => (hb x hx).2)
  have ht : lo ∪ hi ⊆ s := Finset.union_subset hlo hhi
  have hcard := Finset.card_union_le lo hi
  refine ⟨lo ∪ hi, ht, by omega, mem_subfamily ht hmin, mem_subfamily ht hmax, ?_⟩
  intro x hx
  exact ⟨hloBound x (mem_subfamily Finset.subset_union_left hx),
    hhiBound x (mem_subfamily Finset.subset_union_right hx)⟩

/-- In dimension zero the retained family may be empty. -/
theorem zero_rank_upper {F : ι → Set E} {s : Finset ι}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (L : E →ₗ[ℝ] ℝ) (u : ℝ)
    (hd : Module.finrank ℝ E = 0)
    (hfeas : (⋂ i ∈ s, F i).Nonempty)
    (hu : ∀ x ∈ (⋂ i ∈ s, F i), L x ≤ u) :
    ∀ x, L x ≤ u := by
  classical
  obtain ⟨t, _, ht, hb⟩ := upper_bound_certificate hc L u hfeas hu
  have he : t = ∅ := Finset.card_eq_zero.mp (by omega)
  intro x
  exact hb x (by simp [he])

end MathEconLib.ConvexCertificate
