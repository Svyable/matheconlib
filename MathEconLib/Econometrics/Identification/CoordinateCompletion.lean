/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification.LinearCompletion
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Restricted coordinate measurements of a finite probability law

When total mass is one, coordinate readings identify a scalar expectation on every
observational fibre exactly when all unread payoff coefficients are equal. Each pair
of unequal unread coefficients gives two indistinguishable point masses with distinct
payoffs. Thus the exact minimum number of coordinate readings is the number of cells
less the size of the largest payoff fibre.

This is a restricted-measurement client of LinearCompletion: one arbitrary weighted
linear measurement always identifies a nonconstant scalar payoff, but even with
known total mass coordinate-only hardware may require all but one cell. Identification
here is global across the simplex, not identification at every individual boundary
law by the same necessary condition.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.Identification

variable {α : Type*} [Fintype α]

/-- The observation consisting of the selected probability coordinates. -/
def coordinateReport (S : Finset α) (p : FinDist α) : S → ℝ :=
  fun i ↦ p.pmf i

/-- Two unread cells with different coefficients are an exact obstruction, witnessed
by the two point masses rather than an infinitesimal perturbation. -/
theorem coordinate_point_mass_obstruction [DecidableEq α] (S : Finset α) (a : α → ℝ)
    {i j : α} (hi : i ∉ S) (hj : j ∉ S) (hne : a i ≠ a j) :
    coordinateReport S (FinDist.pure i) = coordinateReport S (FinDist.pure j) ∧
      (FinDist.pure i).expect a ≠ (FinDist.pure j).expect a := by
  refine ⟨?_, ?_⟩
  · funext k
    change (FinDist.pure i).pmf k = (FinDist.pure j).pmf k
    rw [FinDist.pure_pmf_of_ne (fun he ↦ hi (by rw [he]; exact k.property)),
      FinDist.pure_pmf_of_ne (fun he ↦ hj (by rw [he]; exact k.property))]
  · simpa only [FinDist.expect_pure] using hne

/-- If all unread coefficients are equal, compatible readings and total mass identify
the scalar expectation, including when zero or one cell is unread. -/
theorem expect_eq_of_coordinateReport_eq (S : Finset α) (a : α → ℝ)
    (hconst : ∀ i j, i ∉ S → j ∉ S → a i = a j) (p q : FinDist α)
    (h : coordinateReport S p = coordinateReport S q) : p.expect a = q.expect a := by
  classical
  have hm (i : α) (hi : i ∈ S) : p.pmf i = q.pmf i := congrFun h ⟨i, hi⟩
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  by_cases hex : ∃ i, i ∉ S
  · obtain ⟨k, hk⟩ := hex
    have hterms (i : α) : p.pmf i * (a i - a k) = q.pmf i * (a i - a k) := by
      by_cases hi : i ∈ S
      · rw [hm i hi]
      · rw [hconst i k hi hk, sub_self, mul_zero, mul_zero]
    have hsum : (∑ i, p.pmf i * (a i - a k)) = (∑ i, q.pmf i * (a i - a k)) :=
      Finset.sum_congr rfl (fun i _ ↦ hterms i)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, q.sum_one,
      one_mul] at hsum
    linarith only [hsum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hm i (by by_contra hi; exact hex ⟨i, hi⟩)]

/-- Global coordinate identification in native EC1 is equivalent to constancy of the
payoff coefficients on the unread set. Individual boundary fibres can be easier. -/
theorem coordinate_identifies_iff (S : Finset α) (a : α → ℝ) :
    (∀ p : FinDist α, IsPointIdentified Set.univ (coordinateReport S)
      (fun q ↦ q.expect a) (coordinateReport S p)) ↔
      ∀ i j, i ∉ S → j ∉ S → a i = a j := by
  classical
  constructor
  · intro hid i j hi hj
    by_contra hne
    obtain ⟨he, ht⟩ := coordinate_point_mass_obstruction S a hi hj hne
    exact not_isPointIdentified_of_ne (Set.mem_univ _) rfl (Set.mem_univ _) he.symm ht
      (hid (FinDist.pure i))
  · intro hc p
    exact isPointIdentified_iff.mpr ⟨p, Set.mem_univ _, rfl,
      fun q _ hq ↦ expect_eq_of_coordinateReport_eq S a hc q p hq⟩

/-- The payoff fibre of a cell. -/
def coefficientFibre (a : α → ℝ) (i : α) : Finset α := by
  classical
  exact Finset.univ.filter fun j ↦ a j = a i

/-- The largest number of cells with one common payoff coefficient. -/
def maxFibreCard (a : α → ℝ) : ℕ :=
  Finset.univ.sup fun i ↦ (coefficientFibre a i).card

private theorem mem_coefficientFibre (a : α → ℝ) (i j : α) :
    j ∈ coefficientFibre a i ↔ a j = a i := by
  classical
  simp [coefficientFibre]

section CoordinateCount

/-- No identifying coordinate report can employ fewer than n minus the maximum fibre size. -/
theorem coordinate_count_lower (S : Finset α) (a : α → ℝ)
    (hid : ∀ p : FinDist α, IsPointIdentified Set.univ (coordinateReport S)
      (fun q ↦ q.expect a) (coordinateReport S p)) :
    Fintype.card α - maxFibreCard a ≤ S.card := by
  classical
  have hc := (coordinate_identifies_iff S a).mp hid
  have hmiss : Sᶜ.card ≤ maxFibreCard a := by
    by_cases he : Sᶜ.Nonempty
    · obtain ⟨i, hi⟩ := he
      have hsub : Sᶜ ⊆ coefficientFibre a i := by
        intro j hj
        exact (mem_coefficientFibre a i j).mpr
          (hc j i (Finset.mem_compl.mp hj) (Finset.mem_compl.mp hi))
      exact (Finset.card_le_card hsub).trans
        (Finset.le_sup (f := fun i ↦ (coefficientFibre a i).card) (Finset.mem_univ i))
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [he]
  rw [Finset.card_compl] at hmiss
  omega

/-- The lower bound is attained by measuring the complement of a largest coefficient
fibre. At most one common unread coefficient remains to be reconstructed from total mass. -/
theorem exists_minimum_coordinate_report [Nonempty α] (a : α → ℝ) :
    ∃ S : Finset α,
      (∀ p : FinDist α, IsPointIdentified Set.univ (coordinateReport S)
        (fun q ↦ q.expect a) (coordinateReport S p)) ∧
      S.card = Fintype.card α - maxFibreCard a := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ (coefficientFibre a i).card) Finset.univ_nonempty
  have hmax : maxFibreCard a = (coefficientFibre a i).card := by
    exact le_antisymm (Finset.sup_le fun j hj ↦ hi j hj)
      (Finset.le_sup (f := fun i ↦ (coefficientFibre a i).card) (Finset.mem_univ i))
  refine ⟨(coefficientFibre a i)ᶜ, (coordinate_identifies_iff _ a).mpr ?_, ?_⟩
  · intro j k hj hk
    have hj' : j ∈ coefficientFibre a i := by simpa only [Finset.mem_compl, not_not] using hj
    have hk' : k ∈ coefficientFibre a i := by simpa only [Finset.mem_compl, not_not] using hk
    exact ((mem_coefficientFibre a i j).mp hj').trans
      ((mem_coefficientFibre a i k).mp hk').symm
  · rw [Finset.card_compl, hmax]

end CoordinateCount

/-- Pairwise distinct payoff coefficients have maximum fibre size one. -/
theorem maxFibreCard_of_injective [Nonempty α] (a : α → ℝ) (ha : Function.Injective a) :
    maxFibreCard a = 1 := by
  classical
  have hf (i : α) : coefficientFibre a i = {i} := by
    ext j
    exact (mem_coefficientFibre a i j).trans
      ((ha.eq_iff).trans Finset.mem_singleton.symm)
  unfold maxFibreCard
  have hle : (Finset.univ.sup fun i ↦ (coefficientFibre a i).card) ≤ 1 :=
    Finset.sup_le fun i _ ↦ by simp only [hf, Finset.card_singleton, le_rfl]
  obtain ⟨i⟩ := ‹Nonempty α›
  have hge : 1 ≤ Finset.univ.sup fun i ↦ (coefficientFibre a i).card := by
    simpa only [hf, Finset.card_singleton] using
      (Finset.le_sup (f := fun i ↦ (coefficientFibre a i).card) (Finset.mem_univ i))
  exact le_antisymm hle hge

/-! ### Arbitrary weighted linear measurements -/

/-- The scalar linear probe computing a weighted sum of masses. -/
def weightedProbe (a : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, a i • (LinearMap.proj i : (α → ℝ) →ₗ[ℝ] ℝ)

/-- The weighted probe evaluated on a finite probability law is its expectation. -/
theorem weightedProbe_eq_expect (a : α → ℝ) (p : FinDist α) :
    weightedProbe a p.pmf = p.expect a := by
  simp only [weightedProbe, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    FinDist.expect_eq_sum, smul_eq_mul, mul_comm]

/-- In the simplex, arbitrary scalar probes have exact minimum zero for a constant payoff,
and one otherwise. The coordinate-report count is a restriction of this measurement design. -/
theorem exists_weighted_probes_iff (a : α → ℝ) (k : ℕ) :
    (∃ Q : (α → ℝ) →ₗ[ℝ] (Fin k → ℝ), ∀ p : FinDist α,
      IsPointIdentified Set.univ (fun q : FinDist α ↦ Q q.pmf)
        (fun q ↦ q.expect a) (Q p.pmf)) ↔
      0 < k ∨ ∀ i j, a i = a j := by
  classical
  constructor
  · rintro ⟨Q, hQ⟩
    by_cases hk : 0 < k
    · exact Or.inl hk
    · right
      have hk0 : k = 0 := by omega
      subst k
      intro i j
      have hq : Q (FinDist.pure i).pmf = Q (FinDist.pure j).pmf := Subsingleton.elim _ _
      by_contra hne
      have ht : (FinDist.pure i).expect a ≠ (FinDist.pure j).expect a := by
        simpa only [FinDist.expect_pure] using hne
      exact not_isPointIdentified_of_ne (Set.mem_univ _) rfl (Set.mem_univ _) hq.symm ht
        (hQ (FinDist.pure i))
  · intro h
    rcases h with hk | hc
    · let Q := LinearMap.pi (fun _ : Fin k ↦ weightedProbe a)
      refine ⟨Q, fun p ↦ isPointIdentified_iff.mpr ⟨p, Set.mem_univ _, rfl, ?_⟩⟩
      intro q _ hq
      have hh := congrFun hq (⟨0, hk⟩ : Fin k)
      change weightedProbe a q.pmf = weightedProbe a p.pmf at hh
      simpa only [weightedProbe_eq_expect] using hh
    · refine ⟨0, fun p ↦ isPointIdentified_iff.mpr ⟨p, Set.mem_univ _, rfl, ?_⟩⟩
      intro q _ _
      exact expect_eq_of_coordinateReport_eq ∅ a (fun i j _ _ ↦ hc i j) q p
        (by
          funext i
          exact False.elim (by simpa using i.property))

/-- The rank-nullity completion theorem gives exactly one extra linear probe for a
nonconstant scalar payoff when the original measurement is total mass. -/
theorem mass_completion_rank (a : α → ℝ) (h : ∃ i j, a i ≠ a j) :
    Module.finrank ℝ ((weightedProbe a).comp (weightedProbe (fun _ ↦ 1 : α → ℝ)).ker.subtype).range
      = 1 := by
  classical
  let M := weightedProbe (fun _ ↦ 1 : α → ℝ)
  let P := weightedProbe a
  have h₁ : Module.finrank ℝ (P.comp M.ker.subtype).range ≤ 1 :=
    (exists_linear_probes_iff M P 1).mp
      ⟨LinearMap.pi (fun _ : Fin 1 ↦ P), fun x _ hx ↦ congrFun hx 0⟩
  have h₀ : ¬ Module.finrank ℝ (P.comp M.ker.subtype).range ≤ 0 := by
    intro hz
    obtain ⟨Q, hQ⟩ := (exists_linear_probes_iff M P 0).mpr hz
    obtain ⟨i, j, hij⟩ := h
    let v := (FinDist.pure i).pmf - (FinDist.pure j).pmf
    have hvM : M v = 0 := by
      change weightedProbe (fun _ ↦ 1) ((FinDist.pure i).pmf - (FinDist.pure j).pmf) = 0
      rw [map_sub, weightedProbe_eq_expect, weightedProbe_eq_expect, FinDist.expect_pure,
        FinDist.expect_pure, sub_self]
    have hvP := hQ v hvM (Subsingleton.elim _ _)
    change weightedProbe a ((FinDist.pure i).pmf - (FinDist.pure j).pmf) = 0 at hvP
    rw [map_sub, weightedProbe_eq_expect, weightedProbe_eq_expect, FinDist.expect_pure,
      FinDist.expect_pure] at hvP
    exact hij (sub_eq_zero.mp hvP)
  change Module.finrank ℝ (P.comp M.ker.subtype).range = 1
  omega

end MathEconLib.Identification
