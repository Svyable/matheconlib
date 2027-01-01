/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.EmpiricalSharp
public import MathEconLib.Probability.FinDist.FibreResampling
import Mathlib.Data.Fintype.EquivFin

/-!
# When can anonymization replace a statistical decoder?

A deterministic report on words admits a common reverse channel for every strictly
positive IID law exactly when it separates different histograms. In this case the
uniform resampling kernel already preserves every exchangeable law, including laws
that assign zero probability to some words. No prior is needed to choose the decoder.

For the histogram report itself, a randomized downstream disclosure survives this
operation under every input law exactly when it ignores the order of observations.
At minimum size, even a randomized lossless encoder must report the histogram up to
relabeling. With more messages, it can still implement the same resampling channel.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Empirical

open FibreResampling

variable {α M : Type*} [Fintype α] [Nonempty α] {n : ℕ}

section Histogram

variable [DecidableEq α]

/-- The decoder at a word's histogram is the conditional uniform row at that word. -/
theorem reconstruct_eq_kernel (x : Fin n → α) :
    reconstruct (histogram x) = kernel histogram x := by
  apply FinDist.ext
  intro y
  exact (kernel_apply histogram x y).symm

/-- A channel on ordered samples survives histogram resampling for all input laws
exactly when permuting the dates leaves its output law unchanged. -/
theorem histogram_disclosure_iff [Fintype M] (q : (Fin n → α) → FinDist M) :
    (∀ d, finMixture (finMixture d (kernel histogram)) q = finMixture d q) ↔
      ∀ (x : Fin n → α) (σ : Equiv.Perm (Fin n)), q (x ∘ σ) = q x := by
  rw [disclosure_iff]
  constructor
  · exact fun h x σ ↦ h _ _ (histogram_eq_iff.mpr (letterCount_comp_perm x σ))
  · intro h x y he
    obtain ⟨σ, rfl⟩ := exists_perm_of_letterCount_eq (histogram_eq_iff.mp he)
    exact h y σ

end Histogram

variable [DecidableEq M] (r : (Fin n → α) → M)

/-- Any refinement of the histogram preserves all exchangeable laws by uniform resampling. -/
theorem resample_exchangeable
    (hr : ∀ x y, r x = r y → histogram x = histogram y)
    (d : FinDist (Fin n → α))
    (hd : ∀ (x : Fin n → α) (σ : Equiv.Perm (Fin n)), d.pmf (x ∘ σ) = d.pmf x) :
    finMixture d (kernel r) = d := by
  classical
  apply (invariant_iff r d).mpr
  intro x y he
  obtain ⟨σ, rfl⟩ := exists_perm_of_letterCount_eq (histogram_eq_iff.mp (hr x y he))
  exact hd y σ

/-- Decode a realized report by the uniform law on its fibre. The value at an unused
message is arbitrary and cannot affect the output distribution. -/
noncomputable def reportDecoder (m : M) : FinDist (Fin n → α) :=
  kernel r (Function.invFun r m)

variable [Fintype M]

/-- Compressing and decoding implements the fibre kernel on every input law. -/
theorem reportDecoder_law (d : FinDist (Fin n → α)) :
    finMixture (finMixture d (fun x ↦ FinDist.pure (r x))) (reportDecoder r) =
      finMixture d (kernel r) := by
  rw [finMixture_assoc]
  refine congrArg (finMixture d) (funext fun x ↦ ?_)
  rw [finMixture_pure_left]
  exact kernel_eq_of_report_eq r (Function.invFun_eq ⟨x, rfl⟩)

/-- A common decoder for all full-support IID laws exists exactly when the report
determines the histogram. The constructive direction uses only uniform resampling. -/
theorem iid_decoder_iff :
    (∃ D : M → FinDist (Fin n → α), ∀ p : FinDist α, (∀ a, 0 < p.pmf a) →
      finMixture (finMixture (iid n p) (fun x ↦ FinDist.pure (r x))) D = iid n p) ↔
    ∀ x y, r x = r y → histogram x = histogram y := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨read, hr⟩ := exists_histogram_reader (fun x ↦ FinDist.pure (r x)) D hD
    have he (x) : read (r x) = histogram x :=
      hr x (r x) (by rw [pure_pmf_self]; exact zero_lt_one)
    intro x y h
    rw [← he x, ← he y, h]
  · intro hr
    refine ⟨reportDecoder r, fun p _ ↦ ?_⟩
    rw [reportDecoder_law]
    exact resample_exchangeable r hr _ (iid_comp_perm p)

section Randomized

variable [DecidableEq α] (E : (Fin n → α) → FinDist M)
  (D : M → FinDist (Fin n → α))
  (h : ∀ p : FinDist α, (∀ a, 0 < p.pmf a) →
    finMixture (finMixture (iid n p) E) D = iid n p)

include h

omit [DecidableEq M] in
/-- Every randomized encoder admitting exact recovery for all full-support IID laws
also admits a decoder implementing histogram resampling on every input law. -/
theorem universal_resampling_decoder :
    ∃ read : M → Sym α n, ∀ d : FinDist (Fin n → α),
      finMixture (finMixture d E) (fun m ↦ reconstruct (read m)) =
        finMixture d (kernel histogram) := by
  obtain ⟨read, hr⟩ := exists_histogram_reader E D h
  refine ⟨read, fun d ↦ ?_⟩
  rw [finMixture_assoc]
  refine congrArg (finMixture d) (funext fun x ↦ ?_)
  rw [← reconstruct_eq_kernel]
  apply FinDist.ext
  intro y
  rw [finMixture_pmf]
  calc
    _ = ∑ m, (E x).pmf m * (reconstruct (histogram x)).pmf y := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rcases ((E x).nonneg m).eq_or_lt with hm | hm
      · rw [← hm, zero_mul, zero_mul]
      · rw [hr x m hm]
    _ = _ := by rw [← Finset.sum_mul, sum_one, one_mul]

omit [DecidableEq α] in
/-- At the minimum message count, the encoder must be a deterministic relabeling
of the histogram. Randomization can only split a histogram if extra labels exist. -/
theorem optimal_encoder_rigid
    (hc : Fintype.card M = (n + Fintype.card α - 1).choose (Fintype.card α - 1)) :
    ∃ e : M ≃ Sym α n, ∀ x, E x = FinDist.pure (e.symm (histogram x)) := by
  classical
  obtain ⟨read, hr⟩ := exists_histogram_reader E D h
  have hs : Function.Surjective read := by
    intro t
    obtain ⟨x, rfl⟩ := histogram_surjective α n t
    obtain ⟨m, hm⟩ := (E x).exists_pmf_pos
    exact ⟨m, hr x m hm⟩
  have hb : Function.Bijective read :=
    (Fintype.bijective_iff_surjective_and_card read).mpr
      ⟨hs, hc.trans (card_histogram α n).symm⟩
  let e := Equiv.ofBijective read hb
  refine ⟨e, fun x ↦ eq_pure_of_pmf_eq_one ?_⟩
  calc
    _ = ∑ m, (E x).pmf m := by
      symm
      refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun m _ hne ↦ ?_
      refine le_antisymm (le_of_not_gt fun hp ↦ hne ?_) ((E x).nonneg m)
      exact e.injective ((hr x m hp).trans (e.apply_symm_apply (histogram x)).symm)
    _ = 1 := (E x).sum_one

end Randomized

end MathEconLib.Probability.FinDist.Empirical
