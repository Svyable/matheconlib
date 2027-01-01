/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.EmpiricalSharp
public import MathEconLib.Probability.FinDist.FibreResampling

/-!
# When can anonymization replace a statistical decoder?

A deterministic report on words admits a common reverse channel for every strictly
positive IID law exactly when it separates different histograms. In this case the
uniform resampling kernel already preserves every exchangeable law, including laws
that assign zero probability to some words. No prior is needed to choose the decoder.

For the histogram report itself, a randomized downstream disclosure survives this
operation under every input law exactly when it ignores the order of observations.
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

end MathEconLib.Probability.FinDist.Empirical
