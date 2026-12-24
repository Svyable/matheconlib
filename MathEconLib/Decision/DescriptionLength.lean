/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.InformationTheory.Coding.KraftMcMillan
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field

/-!
# Literal code lengths, ideal lengths, and Shannon's bound

A decision maker who writes a policy down as a string of symbols from a finite alphabet `α`
(for instance a list of rules) and sends each symbol through a binary codebook `c : α → List Bool`
pays the **literal** length of the concatenated message, an integer number of bits. Minimum
description length reasoning in the tradition of Rissanen's MDL principle often works instead with
an **ideal** length `ℓ : α → ℝ`, such as `-log₂ q(a)` for a model `q`; this is a real-valued
objective and need not be the length of any message.

This file keeps the two apart.

* For ideal lengths that satisfy Kraft's inequality `∑ 2^{-ℓ(a)} ≤ 1`, the mean length under
  any distribution `p` is at least the entropy of `p` in bits (Shannon's source-coding bound,
  proved here from Gibbs's inequality).
* For a literal, uniquely decodable codebook, the Kraft–McMillan inequality (from Mathlib) makes
  its codeword lengths satisfy Kraft's inequality, so Shannon's bound applies to them; in addition
  every codeword has at least one bit, because a uniquely decodable code never contains the empty
  word.
* Consequently the literal length of a message of `L` symbols is at least
  `L · max 1 H(type)`, where `type` is the empirical frequency of the symbols in the message.
* The `max 1` part is a property of literal codes only: an ideal length assignment can meet
  Kraft's inequality with equality and still give a three-symbol message length zero
  (`ideal_length_below_symbol_count`).

The Kraft step follows the corresponding lemma of the Lean formalization of Rissanen (1978) at
`github.com/vltanh/lean4-rissanen1978` (Apache-2.0, inspected at commit
`72a2b07c102b4a4352c68f9d4b11bc398f7e1f9f`, `kraft_of_decodable`), rewritten for this library's
toolchain; Shannon's bound is proved here directly from `log x ≤ x - 1`. That repository builds on
a newer Lean release and is not a dependency.

## Main definitions

* `DescriptionLength.entropyBits`: Shannon entropy in bits.
* `DescriptionLength.kraftSum`: the Kraft sum `∑ 2^{-ℓ(a)}` of real lengths.
* `DescriptionLength.messageLength`: literal length of the concatenated codewords of a message.
* `DescriptionLength.typeOf`: empirical symbol frequencies of a message.

## Main statements

* `DescriptionLength.entropyBits_le_mean_length`: Shannon's bound for Kraft lengths.
* `DescriptionLength.kraftSum_length_le_one`: Kraft–McMillan for a literal codebook.
* `DescriptionLength.messageCode_injective`: messages are recovered from their encodings.
* `DescriptionLength.length_mul_max_le_messageLength`: `L · max 1 H(type) ≤` literal length.
* `DescriptionLength.ideal_length_below_symbol_count`: the integer floor fails for ideal lengths.

## References

* B. McMillan, Two inequalities implied by unique decipherability (1956).
* C. E. Shannon, A mathematical theory of communication (1948).
* J. Rissanen, Modeling by shortest data description, Automatica 14 (1978).

## Tags

minimum description length, Kraft inequality, source coding, entropy, codes
-/

@[expose] public section

open Real Finset

namespace MathEconLib.Decision.DescriptionLength

noncomputable section

variable {α : Type*}

/-- Shannon entropy of a finite distribution, in bits. -/
def entropyBits [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, -(p a * logb 2 (p a))

/-- Kraft sum `∑ₐ 2^{-ℓ(a)}` of real lengths `ℓ`. -/
def kraftSum [Fintype α] (ℓ : α → ℝ) : ℝ :=
  ∑ a, (2 : ℝ) ^ (-ℓ a)

/-! ### Shannon's bound for Kraft lengths -/

/-- One symbol's share of the Gibbs inequality, the elementary bound `log x ≤ x - 1`. -/
theorem mul_neg_logb_sub_le {p ℓ : ℝ} (hp : 0 ≤ p) :
    p * (-logb 2 p - ℓ) ≤ ((2 : ℝ) ^ (-ℓ) - p) / log 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hq : 0 < (2 : ℝ) ^ (-ℓ) := rpow_pos_of_pos two_pos _
  rcases hp.eq_or_lt with h | h
  · subst h
    simpa using div_nonneg hq.le hl2.le
  · have h1 : -logb 2 p - ℓ = log ((2 : ℝ) ^ (-ℓ) / p) / log 2 := by
      rw [log_div hq.ne' h.ne', log_rpow two_pos, logb]
      field_simp
      ring
    have h2 : log ((2 : ℝ) ^ (-ℓ) / p) ≤ (2 : ℝ) ^ (-ℓ) / p - 1 :=
      log_le_sub_one_of_pos (div_pos hq h)
    rw [h1]
    calc p * (log ((2 : ℝ) ^ (-ℓ) / p) / log 2)
        ≤ p * (((2 : ℝ) ^ (-ℓ) / p - 1) / log 2) := by gcongr
      _ = ((2 : ℝ) ^ (-ℓ) - p) / log 2 := by
        rw [div_sub_one h.ne', mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ h.ne']

/-- **Shannon's source-coding bound.** If real lengths satisfy Kraft's inequality, their mean
under any distribution is at least the entropy in bits. -/
theorem entropyBits_le_mean_length [Fintype α] {p ℓ : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1)
    (hℓ : kraftSum ℓ ≤ 1) : entropyBits p ≤ ∑ a, p a * ℓ a := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hsum : ∑ a, p a * (-logb 2 (p a) - ℓ a) ≤ (kraftSum ℓ - 1) / log 2 := by
    calc ∑ a, p a * (-logb 2 (p a) - ℓ a)
        ≤ ∑ a, ((2 : ℝ) ^ (-ℓ a) - p a) / log 2 :=
          sum_le_sum fun a _ ↦ mul_neg_logb_sub_le (hp a)
      _ = (kraftSum ℓ - 1) / log 2 := by
          rw [← sum_div, sum_sub_distrib, hp1, kraftSum]
  have hle : (kraftSum ℓ - 1) / log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le
  have heq : ∑ a, p a * (-logb 2 (p a) - ℓ a) = entropyBits p - ∑ a, p a * ℓ a := by
    rw [entropyBits, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  linarith

/-! ### Literal codebooks -/

/-- **Kraft–McMillan for a literal codebook.** The lengths of an injective binary codebook whose
codewords form a uniquely decodable code satisfy Kraft's inequality. -/
theorem kraftSum_length_le_one [Fintype α] (c : α → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) :
    kraftSum (fun a ↦ ((c a).length : ℝ)) ≤ 1 := by
  classical
  have h1 := InformationTheory.IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one
    (S := univ.image c) (by simpa using hdec)
  rw [sum_image fun i _ j _ h ↦ hc h] at h1
  refine le_of_eq_of_le (sum_congr rfl fun a _ ↦ ?_) h1
  rw [rpow_neg two_pos.le, rpow_natCast]
  simp

/-- A uniquely decodable codebook spends at least one bit on every symbol. -/
theorem one_le_length (c : α → List Bool)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (a : α) :
    1 ≤ (c a).length :=
  Nat.one_le_iff_ne_zero.mpr fun h ↦ hdec.epsilon_notMem ⟨a, List.length_eq_zero_iff.mp h⟩

/-- Literal length, in bits, of the concatenated codewords of a message. -/
def messageLength (c : α → List Bool) (xs : List α) : ℕ :=
  (xs.map c).flatten.length

theorem messageLength_eq_sum (c : α → List Bool) (xs : List α) :
    messageLength c xs = (xs.map fun x ↦ (c x).length).sum := by
  simp [messageLength, List.length_flatten, List.map_map, Function.comp_def]

/-- A uniquely decodable injective codebook encodes messages injectively. -/
theorem messageCode_injective (c : α → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) :
    Function.Injective fun xs : List α ↦ (xs.map c).flatten := by
  intro xs ys h
  have h1 : xs.map c = ys.map c := hdec _ _ (by simp) (by simp) h
  exact List.map_injective_iff.mpr hc h1

/-- **Integer floor.** A literal message is at least as long, in bits, as its number of
symbols. -/
theorem length_le_messageLength (c : α → List Bool)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (xs : List α) :
    xs.length ≤ messageLength c xs := by
  rw [messageLength_eq_sum]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := one_le_length c hdec x
    omega

/-! ### Empirical types and the entropy floor -/

variable [DecidableEq α]

/-- Empirical frequency of each symbol in a message. -/
def typeOf (xs : List α) (a : α) : ℝ :=
  (xs.count a : ℝ) / xs.length

theorem sum_map_eq_sum_count [Fintype α] (f : α → ℝ) (xs : List α) :
    (xs.map f).sum = ∑ a, (xs.count a : ℝ) * f a := by
  rw [Finset.sum_list_map_count, ← Finset.sum_subset (subset_univ xs.toFinset)]
  · simp only [nsmul_eq_mul]
  · intro a _ ha
    rw [List.count_eq_zero_of_not_mem (by simpa using ha)]
    simp

theorem typeOf_nonneg (xs : List α) (a : α) : 0 ≤ typeOf xs a := by
  unfold typeOf
  positivity

theorem sum_typeOf [Fintype α] {xs : List α} (hxs : xs ≠ []) : ∑ a, typeOf xs a = 1 := by
  have hL : (xs.length : ℝ) ≠ 0 := by simpa using hxs
  have h := sum_map_eq_sum_count (fun _ ↦ (1 : ℝ)) xs
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h
  simp only [typeOf]
  rw [← sum_div, ← h, div_self hL]

/-- **Entropy floor for a literal message.** The literal length of a message is at least its
number of symbols times the entropy of its empirical type (Shannon's bound applied to the
type, with Kraft's inequality supplied by Kraft–McMillan). -/
theorem length_mul_entropyBits_le_messageLength [Fintype α] (c : α → List Bool)
    (hc : Function.Injective c) (hdec : InformationTheory.IsUniquelyDecodable (Set.range c))
    (xs : List α) :
    (xs.length : ℝ) * entropyBits (typeOf xs) ≤ messageLength c xs := by
  rcases eq_or_ne xs [] with rfl | hxs
  · simp
  have hL : (0 : ℝ) < xs.length := by
    exact_mod_cast List.length_pos_iff.mpr hxs
  have h1 := entropyBits_le_mean_length (typeOf_nonneg xs) (sum_typeOf hxs)
    (kraftSum_length_le_one c hc hdec)
  have h2 : (messageLength c xs : ℝ) =
      xs.length * ∑ a, typeOf xs a * ((c a).length : ℝ) := by
    rw [messageLength_eq_sum, Nat.cast_list_sum, List.map_map]
    rw [show ((Nat.cast : ℕ → ℝ) ∘ fun x ↦ (c x).length) = fun x ↦ ((c x).length : ℝ) from rfl,
      sum_map_eq_sum_count, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [typeOf]
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 hL.le

/-- **Literal description floor.** A message of `L` symbols through a uniquely decodable
codebook costs at least `L · max 1 H(type)` bits. -/
theorem length_mul_max_le_messageLength [Fintype α] (c : α → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (xs : List α) :
    (xs.length : ℝ) * max 1 (entropyBits (typeOf xs)) ≤ messageLength c xs := by
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_one]
  exact max_le (by exact_mod_cast length_le_messageLength c hdec xs)
    (length_mul_entropyBits_le_messageLength c hc hdec xs)

/-! ### Ideal lengths are not literal lengths -/

/-- **The integer floor fails for ideal lengths.** The constant ideal length `0` on a one-symbol
alphabet meets Kraft's inequality with equality, yet assigns total length `0` to a message of
three symbols. Every literal uniquely decodable codebook spends at least three bits on the same
message (`length_le_messageLength`), so Shannon's bound is the only floor that transfers from
literal to ideal lengths. -/
theorem ideal_length_below_symbol_count :
    ∃ ℓ : Unit → ℝ, kraftSum ℓ = 1 ∧ ([(), (), ()].map ℓ).sum = 0 ∧
      ([(), (), ()].map ℓ).sum < ([(), (), ()] : List Unit).length :=
  ⟨fun _ ↦ 0, by simp [kraftSum], by simp, by norm_num⟩

/-- The literal side of the contrast: every uniquely decodable codebook on a one-symbol alphabet
spends at least three bits on the three-symbol message. -/
theorem three_le_messageLength_unit (c : Unit → List Bool)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) :
    3 ≤ messageLength c [(), (), ()] := by
  simpa using length_le_messageLength c hdec [(), (), ()]

end

end MathEconLib.Decision.DescriptionLength
