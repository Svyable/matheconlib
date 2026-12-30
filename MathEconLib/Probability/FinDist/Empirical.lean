/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin

/-!
# Reconstructing an ordered IID sample from its histogram

The output alphabet is `Sym α n`, the multisets of size `n`. A multiset stores exactly the
letter multiplicities, with no impossible messages. The decoder uses the cardinality of a
nonempty orbit, so it works even on messages of probability zero. Its fixed laws are precisely
the permutation-invariant laws. In particular, one decoder works for every IID law.

The permutation lemmas and fiber argument are adapted from the anonymous GL(n) project,
`constantterm/gln`, `ForMathlib/Entropy/MethodOfTypes.lean`, Apache 2.0,
revision `9924a353b78b2920c20fdf585ae0e302d6206451`. Changes include explicit decidable
equality and the connection to multisets and finite mixtures. The statistical application
is classical sufficiency (Fisher–Neyman factorization), here by direct finite counting.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Empirical

open Finset

variable {α : Type*} {n : ℕ}

/-- Forget the order of a sample, retaining all multiplicities. -/
def histogram (w : Fin n → α) : Sym α n :=
  ⟨↑(List.ofFn w), by simp⟩

/-- Every size-`n` multiset occurs, including the unique empty histogram at `n = 0`. -/
theorem histogram_surjective (α : Type*) (n : ℕ) :
    Function.Surjective (histogram (α := α) (n := n)) := by
  rintro ⟨s, rfl⟩
  induction s using Quot.inductionOn with
  | h l =>
    refine ⟨l.get, Sym.ext ?_⟩
    change (↑(List.ofFn l.get) : Multiset α) = ↑l
    rw [List.ofFn_get]

section Counts

variable [DecidableEq α]

/-- The count vector indexed by the letters of the alphabet. -/
def letterCount (w : Fin n → α) (a : α) : ℕ := #{i | w i = a}

/-- Permuting the positions preserves each letter count. -/
theorem letterCount_comp_perm (w : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    letterCount (w ∘ σ) = letterCount w :=
  funext fun _ ↦ card_equiv σ (by simp)

/-- Match positions letter by letter and assemble the bijections into a permutation. -/
theorem exists_perm_of_letterCount_eq {w v : Fin n → α} (h : letterCount w = letterCount v) :
    ∃ σ : Equiv.Perm (Fin n), w = v ∘ σ := by
  let e (a : α) : {i // w i = a} ≃ {i // v i = a} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype, letterCount] using congrFun h a)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A coordinate of the histogram counts positions carrying that letter. -/
theorem count_histogram (w : Fin n → α) (a : α) :
    Multiset.count a (histogram w : Multiset α) = letterCount w a := by
  change Multiset.count a (↑(List.ofFn w)) = _
  rw [Multiset.coe_count, List.count_ofFn]
  rfl

/-- The histogram and the count vector induce exactly the same partition of the sample. -/
theorem histogram_eq_iff {x y : Fin n → α} :
    histogram x = histogram y ↔ letterCount x = letterCount y := by
  rw [← Sym.coe_inj, Multiset.ext, funext_iff]
  simp only [count_histogram]

end Counts

/-- Stars and bars, with a positive alphabet size and no restriction on the sample size. -/
theorem card_histogram (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (n : ℕ) :
    Fintype.card (Sym α n) = (n + Fintype.card α - 1).choose (Fintype.card α - 1) := by
  rw [Sym.card_sym_eq_choose, Nat.add_comm (Fintype.card α)]
  have := Fintype.card_pos (α := α)
  exact Nat.choose_symm_of_eq_add (by omega)

variable [Fintype α]

/-- The product law of `n` IID draws, including the empty product. -/
noncomputable def iid (n : ℕ) (p : FinDist α) : FinDist (Fin n → α) :=
  ⟨fun w ↦ ∏ i, p.pmf (w i), fun _ ↦ prod_nonneg fun _ _ ↦ p.nonneg _, by
    rw [← Fintype.sum_pow, p.sum_one, one_pow]⟩

/-- Ordered word probabilities are products of the corresponding letter masses. -/
theorem iid_pmf (n : ℕ) (p : FinDist α) (w : Fin n → α) :
    (iid n p).pmf w = ∏ i, p.pmf (w i) := rfl

/-- Reordering an IID word does not affect its mass, even when some factors vanish. -/
theorem iid_comp_perm (p : FinDist α) (w : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (iid n p).pmf (w ∘ σ) = (iid n p).pmf w :=
  Equiv.prod_comp σ (fun i ↦ p.pmf (w i))

variable [DecidableEq α]

/-- The words with a given count vector. -/
def fiber (t : Sym α n) : Finset (Fin n → α) := {w | histogram w = t}

/-- The decoder never has to choose a fallback distribution. -/
theorem fiber_nonempty (t : Sym α n) : (fiber t).Nonempty := by
  obtain ⟨w, hw⟩ := histogram_surjective α n t
  exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩

/-- Compress a law via the deterministic channel that reports the histogram. -/
noncomputable def compress (d : FinDist (Fin n → α)) : FinDist (Sym α n) :=
  finMixture d (fun w ↦ FinDist.pure (histogram w))

/-- The mass of a report is the sum of the masses of its possible words. -/
theorem compress_pmf (d : FinDist (Fin n → α)) (t : Sym α n) :
    (compress d).pmf t = ∑ w ∈ fiber t, d.pmf w := by
  simp only [compress, finMixture_pmf, pure_pmf, fiber, sum_filter, mul_ite, mul_one, mul_zero]

/-- Draw uniformly from the reported fiber. The row depends only on the message. -/
noncomputable def reconstruct (t : Sym α n) : FinDist (Fin n → α) :=
  ⟨fun w ↦ if histogram w = t then ((fiber t).card : ℝ)⁻¹ else 0,
    fun w ↦ by dsimp only; split <;> positivity, by
    have h : ((fiber t).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (fiber_nonempty t)).ne'
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ h⟩

/-- The row has a constant positive mass on the reported fiber and zero elsewhere. -/
theorem reconstruct_pmf (t : Sym α n) (w : Fin n → α) :
    (reconstruct t).pmf w = if histogram w = t then ((fiber t).card : ℝ)⁻¹ else 0 := rfl

/-- Each output word gets the average input mass over its orbit. -/
theorem reconstructed_pmf (d : FinDist (Fin n → α)) (w : Fin n → α) :
    (finMixture (compress d) reconstruct).pmf w =
      (compress d).pmf (histogram w) * ((fiber (histogram w)).card : ℝ)⁻¹ := by
  simp only [finMixture_pmf, reconstruct_pmf, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- Uniform reconstruction fixes exactly the exchangeable finite laws. -/
theorem reconstruct_iff (d : FinDist (Fin n → α)) :
    finMixture (compress d) reconstruct = d ↔
      ∀ (w : Fin n → α) (σ : Equiv.Perm (Fin n)), d.pmf (w ∘ σ) = d.pmf w := by
  constructor
  · intro h w σ
    rw [← h, reconstructed_pmf, reconstructed_pmf,
      histogram_eq_iff.mpr (letterCount_comp_perm w σ)]
  · intro h
    apply FinDist.ext
    intro w
    have hs : (∑ v ∈ fiber (histogram w), d.pmf v) =
        ∑ _v ∈ fiber (histogram w), d.pmf w := by
      refine sum_congr rfl fun v hv ↦ ?_
      obtain ⟨σ, rfl⟩ := exists_perm_of_letterCount_eq
        (histogram_eq_iff.mp (mem_filter.mp hv).2)
      exact h w σ
    have hc : ((fiber (histogram w)).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (fiber_nonempty _)).ne'
    rw [reconstructed_pmf, compress_pmf, hs, sum_const, nsmul_eq_mul, mul_comm _ (d.pmf w),
      mul_assoc, mul_inv_cancel₀ hc, mul_one]

/-- One parameter-independent reverse channel recovers every IID law, including boundary laws. -/
theorem reconstruct_iid (n : ℕ) (p : FinDist α) :
    finMixture (compress (iid n p)) reconstruct = iid n p :=
  (reconstruct_iff _).mpr (iid_comp_perm p)

end MathEconLib.Probability.FinDist.Empirical
