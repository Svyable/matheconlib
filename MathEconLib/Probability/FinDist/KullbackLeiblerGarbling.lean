/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeiblerChainRule
import Mathlib.Tactic.Linarith

/-!
# Garbling and exact posterior divergence loss

A common finite kernel maps two input laws to two output laws. The information lost by the
garbling is exactly the output-weighted divergence of the reverse conditional laws. Null output
histories contribute zero. This is classical conditional relative entropy (Cover–Thomas, 2006,
§2.5); the proof uses the existing finite joint chain rule, not a second log-sum proof.

## Tags

relative entropy, garbling, Bayesian posterior, data processing
-/

@[expose] public section

open BigOperators
open scoped ENNReal

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Reverse conditional law of the input given an output. At a null output the input prior
is a harmless default; no positive-probability claim depends on it. -/
noncomputable def garblingPosterior (μ : FinDist α) (K : α → FinDist β) (b : β) :
    FinDist α :=
  if h : 0 < (finMixture μ K).pmf b then
    ⟨fun a ↦ μ.pmf a * (K a).pmf b / (finMixture μ K).pmf b,
      fun a ↦ div_nonneg (mul_nonneg (μ.nonneg a) ((K a).nonneg b)) h.le,
      by
        rw [← Finset.sum_div, ← finMixture_pmf, div_self h.ne']⟩
  else μ

/-- Bayes' identity at a positive output mass. -/
lemma garblingPosterior_pmf_of_pos (μ : FinDist α) (K : α → FinDist β) (b : β)
    (h : 0 < (finMixture μ K).pmf b) (a : α) :
    (garblingPosterior μ K b).pmf a =
      μ.pmf a * (K a).pmf b / (finMixture μ K).pmf b := by
  unfold garblingPosterior
  rw [dite_eq_left h]

/-- Multiplication by the output probability recovers the joint mass even for null outputs. -/
lemma garblingPosterior_mass (μ : FinDist α) (K : α → FinDist β) (a : α) (b : β) :
    (finMixture μ K).pmf b * (garblingPosterior μ K b).pmf a =
      μ.pmf a * (K a).pmf b := by
  rcases eq_or_lt_of_le ((finMixture μ K).nonneg b) with h | h
  · have hle : μ.pmf a * (K a).pmf b ≤ (finMixture μ K).pmf b := by
      rw [finMixture_pmf]
      exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (μ.nonneg i) ((K i).nonneg b))
        (Finset.mem_univ a)
    have hz : μ.pmf a * (K a).pmf b = 0 :=
      le_antisymm (le_trans hle (le_of_eq h.symm)) (mul_nonneg (μ.nonneg a) ((K a).nonneg b))
    rw [← h, zero_mul, hz]
  · rw [garblingPosterior_pmf_of_pos μ K b h, mul_comm, div_mul_cancel₀ _ h.ne']

/-- Coordinate interchange preserves support inclusion. -/
lemma support_subset_swap_iff (A B : FinDist (α × β)) (C D : FinDist (β × α))
    (hA : ∀ a b, A.pmf (a, b) = C.pmf (b, a))
    (hB : ∀ a b, B.pmf (a, b) = D.pmf (b, a)) :
    A.support ⊆ B.support ↔ C.support ⊆ D.support := by
  rw [support_subset_iff, support_subset_iff]
  constructor
  · intro h x hx
    rcases x with ⟨b,a⟩
    rw [← hA]
    exact h (a, b) (by rwa [hB])
  · intro h x hx
    rcases x with ⟨a,b⟩
    rw [hA]
    exact h (b, a) (by rwa [← hB])

/-- Divergence is unaffected by swapping the two coordinates of both joint distributions. -/
lemma klDiv_swap (A B : FinDist (α × β)) (C D : FinDist (β × α))
    (hA : ∀ a b, A.pmf (a, b) = C.pmf (b, a))
    (hB : ∀ a b, B.pmf (a, b) = D.pmf (b, a)) :
    klDiv A B = klDiv C D := by
  have hs := support_subset_swap_iff A B C D hA hB
  by_cases h : A.support ⊆ B.support
  · rw [klDiv_eq_ofReal h, klDiv_eq_ofReal (hs.mp h)]
    congr 1
    rw [klDivReal_eq_sum, klDivReal_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hA, hB]
  · rw [klDiv_of_not_support_subset h, klDiv_of_not_support_subset (fun h' ↦ h (hs.mpr h'))]

/-- Exact loss decomposition, including infinite divergence and null histories.
The forward joint law retains all divergence; reversing the coordinates exposes the lost part. -/
theorem klDiv_garbling_decomposition (μ ν : FinDist α) (K : α → FinDist β) :
    klDiv μ ν = klDiv (finMixture μ K) (finMixture ν K) +
      ∑ b, ENNReal.ofReal ((finMixture μ K).pmf b) *
        klDiv (garblingPosterior μ K b) (garblingPosterior ν K b) := by
  have hf : klDiv (compProd μ K) (compProd ν K) = klDiv μ ν := by
    rw [klDiv_compProd]
    simp [klDiv_self]
  have hs := klDiv_swap (compProd μ K) (compProd ν K)
    (compProd (finMixture μ K) (garblingPosterior μ K))
    (compProd (finMixture ν K) (garblingPosterior ν K))
    (fun a b ↦ (garblingPosterior_mass μ K a b).symm)
    (fun a b ↦ (garblingPosterior_mass ν K a b).symm)
  rw [← hf, hs, klDiv_compProd]

/-- Support-safe data processing, even without an input support hypothesis. -/
theorem klDiv_finMixture_le (μ ν : FinDist α) (K : α → FinDist β) :
    klDiv (finMixture μ K) (finMixture ν K) ≤ klDiv μ ν := by
  rw [klDiv_garbling_decomposition μ ν K]
  exact le_add_of_nonneg_right bot_le

/-- Input support inclusion transports to the output and the reverse conditionals at positive
output masses. No posterior condition is imposed at a null output. -/
lemma garbling_support (μ ν : FinDist α) (K : α → FinDist β)
    (h : μ.support ⊆ ν.support) :
    (finMixture μ K).support ⊆ (finMixture ν K).support ∧
      ∀ b ∈ (finMixture μ K).support,
        (garblingPosterior μ K b).support ⊆ (garblingPosterior ν K b).support := by
  have hf := (compProd_support_subset_iff μ K ν K).2
    ⟨h, fun _ _ ↦ Finset.Subset.refl _⟩
  have hr := (support_subset_swap_iff (compProd μ K) (compProd ν K)
    (compProd (finMixture μ K) (garblingPosterior μ K))
    (compProd (finMixture ν K) (garblingPosterior ν K))
    (fun a b ↦ (garblingPosterior_mass μ K a b).symm)
    (fun a b ↦ (garblingPosterior_mass ν K a b).symm)).1 hf
  exact (compProd_support_subset_iff _ _ _ _).1 hr

/-- The same exact loss in real units when the input divergence is finite. -/
theorem klDivReal_garbling_decomposition (μ ν : FinDist α) (K : α → FinDist β)
    (h : μ.support ⊆ ν.support) :
    klDivReal μ ν h =
      klDivReal (finMixture μ K) (finMixture ν K) (garbling_support μ ν K h).1 +
        (finMixture μ K).expect fun b ↦
          (klDiv (garblingPosterior μ K b) (garblingPosterior ν K b)).toReal := by
  have hf := (compProd_support_subset_iff μ K ν K).2
    ⟨h, fun _ _ ↦ Finset.Subset.refl _⟩
  have hr := (compProd_support_subset_iff (finMixture μ K) (garblingPosterior μ K)
    (finMixture ν K) (garblingPosterior ν K)).2 (garbling_support μ ν K h)
  have hs := congrArg ENNReal.toReal
    (klDiv_swap (compProd μ K) (compProd ν K)
      (compProd (finMixture μ K) (garblingPosterior μ K))
      (compProd (finMixture ν K) (garblingPosterior ν K))
      (fun a b ↦ (garblingPosterior_mass μ K a b).symm)
      (fun a b ↦ (garblingPosterior_mass ν K a b).symm))
  rw [klDiv_eq_ofReal hf, klDiv_eq_ofReal hr,
    ENNReal.toReal_ofReal (klDivReal_nonneg _ _ hf),
    ENNReal.toReal_ofReal (klDivReal_nonneg _ _ hr),
    klDivReal_compProd, klDivReal_compProd] at hs
  simpa [klDiv_self, FinDist.expect_eq_sum] using hs

/-- Under input support inclusion, garbling loses no divergence exactly when the reverse
posteriors coincide at every output reached under the first law. -/
theorem klDiv_finMixture_eq_iff (μ ν : FinDist α) (K : α → FinDist β)
    (h : μ.support ⊆ ν.support) :
    klDiv (finMixture μ K) (finMixture ν K) = klDiv μ ν ↔
      ∀ b ∈ (finMixture μ K).support,
        garblingPosterior μ K b = garblingPosterior ν K b := by
  have hc := (garbling_support μ ν K h).1
  constructor
  · intro he
    have he' := congrArg ENNReal.toReal he
    rw [klDiv_eq_ofReal hc, klDiv_eq_ofReal h,
      ENNReal.toReal_ofReal (klDivReal_nonneg _ _ hc),
      ENNReal.toReal_ofReal (klDivReal_nonneg _ _ h)] at he'
    have hd := klDivReal_garbling_decomposition μ ν K h
    rw [FinDist.expect_eq_sum] at hd
    simp only [smul_eq_mul] at hd
    have hz : (∑ b, (finMixture μ K).pmf b *
        (klDiv (garblingPosterior μ K b) (garblingPosterior ν K b)).toReal) = 0 := by
      linarith only [he', hd]
    intro b hb
    have hnn : ∀ i ∈ (Finset.univ : Finset β), 0 ≤ (finMixture μ K).pmf i *
        (klDiv (garblingPosterior μ K i) (garblingPosterior ν K i)).toReal :=
      fun i _ ↦ mul_nonneg ((finMixture μ K).nonneg i) ENNReal.toReal_nonneg
    have hle : (finMixture μ K).pmf b *
        (klDiv (garblingPosterior μ K b) (garblingPosterior ν K b)).toReal ≤ 0 :=
      (Finset.single_le_sum hnn (Finset.mem_univ b)).trans_eq hz
    have hz' : (finMixture μ K).pmf b *
        (klDiv (garblingPosterior μ K b) (garblingPosterior ν K b)).toReal = 0 :=
      le_antisymm hle (mul_nonneg ((finMixture μ K).nonneg b) ENNReal.toReal_nonneg)
    have hp := (mul_eq_zero.mp hz').resolve_left ((mem_support _).1 hb).ne'
    have hsup := (garbling_support μ ν K h).2 b hb
    rw [klDiv_eq_ofReal hsup, ENNReal.toReal_ofReal (klDivReal_nonneg _ _ hsup)] at hp
    exact (klDivReal_eq_zero_iff _ _ hsup).1 hp
  · intro he
    have hz : ∀ b, ENNReal.ofReal ((finMixture μ K).pmf b) *
        klDiv (garblingPosterior μ K b) (garblingPosterior ν K b) = 0 := by
      intro b
      by_cases hb : b ∈ (finMixture μ K).support
      · rw [he b hb, klDiv_self, mul_zero]
      · rw [(not_mem_support _).1 hb, ENNReal.ofReal_zero, zero_mul]
    have hsum : (∑ b, ENNReal.ofReal ((finMixture μ K).pmf b) *
        klDiv (garblingPosterior μ K b) (garblingPosterior ν K b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ hz b
    rw [klDiv_garbling_decomposition μ ν K, hsum, add_zero]

end MathEconLib.Probability.FinDist
