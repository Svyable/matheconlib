/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Empirical
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimality of the empirical experiment

Suppose a single pair of randomized channels recovers the ordered sample law for **every**
strictly positive distribution on a finite nonempty alphabet. Then every message used by the
encoder determines the sample histogram. In particular even a randomized encoder needs at least
as many messages as there are histograms.

For each letter, give it relative weight two and give every other letter weight one. The
unnormalized weight of a word is two raised to that letter's multiplicity. At each output word,
the constant weights, these weights and their squares give three identities for the incoming
probability masses. Their variance vanishes, forcing each input with positive mass to have the
same multiplicity as the output. This is a finite version of the likelihood-ratio criterion for
minimal sufficiency.

The quantifier over distributions matters. A family consisting of a single strictly positive
law allows a one-message experiment, since a decoder can sample that law unconditionally.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Empirical

open Finset

/-- If the family consists of a single known law, even a strictly positive one, the decoder
can use that law directly. One message suffices regardless of the alphabet or sample size. -/
theorem singleton_reconstruction {α : Type*} [Fintype α] (n : ℕ) (p : FinDist α) :
    finMixture (finMixture (iid n p) (fun _ ↦ FinDist.pure ())) (fun _ ↦ iid n p) = iid n p := by
  apply FinDist.ext
  intro w
  rw [finMixture_pmf, ← sum_mul, FinDist.sum_one, one_mul]

variable {α M : Type*} [Fintype α] [Nonempty α] [Fintype M] {n : ℕ}

private lemma fixed_product (T : (Fin n → α) → FinDist (Fin n → α))
    (h : ∀ p : FinDist α, (∀ a, 0 < p.pmf a) → finMixture (iid n p) T = iid n p)
    (g : α → ℝ) (hg : ∀ a, 0 < g a) (y : Fin n → α) :
    ∑ x : Fin n → α, (∏ i, g (x i)) * (T x).pmf y = ∏ i, g (y i) := by
  let s := ∑ a, g a
  have hs : 0 < s := sum_pos (fun a _ ↦ hg a) univ_nonempty
  let p : FinDist α := ⟨fun a ↦ s⁻¹ * g a, fun a ↦ (mul_pos (inv_pos.mpr hs) (hg a)).le,
    by rw [← mul_sum]; exact inv_mul_cancel₀ hs.ne'⟩
  have hp (x : Fin n → α) : (iid n p).pmf x = s⁻¹ ^ n * ∏ i, g (x i) := by
    rw [iid_pmf]
    change (∏ i, s⁻¹ * g (x i)) = _
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have he := congrArg (fun d : FinDist (Fin n → α) ↦ d.pmf y)
    (h p (fun a ↦ mul_pos (inv_pos.mpr hs) (hg a)))
  simp only [finMixture_pmf, hp, mul_assoc, ← mul_sum] at he
  exact mul_left_cancel₀ (pow_ne_zero n (inv_ne_zero hs.ne')) he

private lemma eq_of_zero_variance {X : Type*} [Fintype X] (q f : X → ℝ) (b : ℝ)
    (hq : ∀ i, 0 ≤ q i) (h₀ : ∑ i, q i = 1) (h₁ : ∑ i, f i * q i = b)
    (h₂ : ∑ i, f i ^ 2 * q i = b ^ 2) {x : X} (hx : 0 < q x) :
    f x = b := by
  have hz : ∑ i, (f i - b) ^ 2 * q i = 0 := by
    calc
      _ = (∑ i, f i ^ 2 * q i) - 2 * b * (∑ i, f i * q i) + b ^ 2 * (∑ i, q i) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [h₀, h₁, h₂]; ring
  have hterm := (sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (sq_nonneg (f i - b)) (hq i))).mp hz x (mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hx.ne'))

private lemma histogram_eq_of_transition (T : (Fin n → α) → FinDist (Fin n → α))
    (h : ∀ p : FinDist α, (∀ a, 0 < p.pmf a) → finMixture (iid n p) T = iid n p)
    {x y : Fin n → α} (hxy : 0 < (T x).pmf y) : histogram x = histogram y := by
  classical
  apply histogram_eq_iff.mpr
  funext a
  let g : α → ℝ := fun b ↦ if b = a then 2 else 1
  have hg (b : α) : 0 < g b := by
    unfold g
    split <;> norm_num
  have h₀ : ∑ z, (T z).pmf y = 1 := by
    simpa only [prod_const_one, one_mul] using
      fixed_product T h (fun _ ↦ 1) (fun _ ↦ one_pos) y
  have h₁ := fixed_product T h g hg y
  have h₂ := fixed_product T h (fun b ↦ g b ^ 2) (fun b ↦ pow_pos (hg b) 2) y
  simp only [prod_pow] at h₂
  have he := eq_of_zero_variance (fun z ↦ (T z).pmf y) (fun z ↦ ∏ i, g (z i))
    (∏ i, g (y i)) (fun z ↦ (T z).nonneg y) h₀ h₁ h₂ hxy
  apply (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa only [g, ← prod_filter, prod_const, letterCount] using he

/-- Every lossless randomized encoding of all strictly positive IID laws permits deterministic
recovery of the histogram from each message the encoder can send. -/
theorem exists_histogram_reader (E : (Fin n → α) → FinDist M)
    (D : M → FinDist (Fin n → α))
    (h : ∀ p : FinDist α, (∀ a, 0 < p.pmf a) →
      finMixture (finMixture (iid n p) E) D = iid n p) :
    ∃ read : M → Sym α n, ∀ x m, 0 < (E x).pmf m → read m = histogram x := by
  choose y hy using fun m ↦ (D m).exists_pmf_pos
  refine ⟨fun m ↦ histogram (y m), fun x m hm ↦ ?_⟩
  let T := fun z ↦ finMixture (E z) D
  have hT (p : FinDist α) (hp : ∀ a, 0 < p.pmf a) : finMixture (iid n p) T = iid n p :=
    (finMixture_assoc (iid n p) E D).symm.trans (h p hp)
  have hxy : 0 < (T x).pmf (y m) := by
    unfold T
    rw [finMixture_pmf]
    exact lt_of_lt_of_le (mul_pos hm (hy m)) (single_le_sum
      (fun j _ ↦ mul_nonneg ((E x).nonneg j) ((D j).nonneg (y m))) (mem_univ m))
  exact (histogram_eq_of_transition T hT hxy).symm

/-- The sharp message bound already holds if reconstruction is required for every strictly
positive alphabet law. Both channels can randomize, and neither can depend on the law. -/
theorem card_le_of_fullSupport_reconstruction (E : (Fin n → α) → FinDist M)
    (D : M → FinDist (Fin n → α))
    (h : ∀ p : FinDist α, (∀ a, 0 < p.pmf a) →
      finMixture (finMixture (iid n p) E) D = iid n p) :
    (n + Fintype.card α - 1).choose (Fintype.card α - 1) ≤ Fintype.card M := by
  classical
  obtain ⟨read, hread⟩ := exists_histogram_reader E D h
  rw [← card_histogram α n]
  apply Fintype.card_le_of_surjective read
  intro t
  obtain ⟨x, rfl⟩ := histogram_surjective α n t
  obtain ⟨m, hm⟩ := (E x).exists_pmf_pos
  exact ⟨m, hread x m hm⟩

/-- In particular, reconstructing every IID law, including those with zero-probability letters,
requires at least as many messages as there are histograms. -/
theorem card_le_of_reconstruction (E : (Fin n → α) → FinDist M)
    (D : M → FinDist (Fin n → α))
    (h : ∀ p : FinDist α, finMixture (finMixture (iid n p) E) D = iid n p) :
    (n + Fintype.card α - 1).choose (Fintype.card α - 1) ≤ Fintype.card M :=
  card_le_of_fullSupport_reconstruction E D (fun p _ ↦ h p)

end MathEconLib.Probability.FinDist.Empirical
