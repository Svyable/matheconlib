/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.FairDivision.Indivisible.RoundRobin

import Mathlib.Tactic.Linarith

/-!
# Quantitative prefix deficits

With item values in [0,1], the positive envy after up to k removals is uniformly bounded by
the truncated difference between the exact universal removal budget and k. A common binary
valuation on a maximizing prefix attains the bound for every greedy tie policy. This uses
the all-budget comparison rather than imposing a new allocation or trace model.

No priority claim is made.
-/

@[expose] public section

namespace MathEconLib.FairDivision

variable {I Good : Type*} [DecidableEq I] [DecidableEq Good]
variable {G : Finset Good} {w : I → Good → ℝ} {turn : Fin G.card → I}

/-- A budget smaller than the prefix deficit leaves at most the unpaid deficit in positive envy
when each item has value at most one. -/
theorem GreedyTrace.exists_removal_residual_le (τ : GreedyTrace G w turn)
    (hw : NonnegOn G w) (hu : ∀ a g, g ∈ G → w a g ≤ 1) (i j : I) (k : ℕ) :
    ∃ R ⊆ bundle τ.alloc j, R.card ≤ k ∧
      max 0 (bundleValue w i (bundle τ.alloc j \ R) -
        bundleValue w i (bundle τ.alloc i)) ≤ (↑(prefixDeficit turn i j - k) : ℝ) := by
  obtain ⟨D, hD, hDcard, hV⟩ := τ.exists_removal_of_prefixDeficit_le
    (i := i) (j := j) hw le_rfl
  by_cases h : D.card ≤ k
  · exact ⟨D, hD, h, max_le (Nat.cast_nonneg _) (le_trans (sub_nonpos.mpr hV)
      (Nat.cast_nonneg _))⟩
  · obtain ⟨R, hR, hRcard⟩ := Finset.exists_subset_card_eq (show k ≤ D.card by omega)
    have hSplit : bundle τ.alloc j \ R = (bundle τ.alloc j \ D) ∪ (D \ R) := by
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hg, hn⟩
        by_cases hd : g ∈ D
        · exact Or.inr ⟨hd, hn⟩
        · exact Or.inl ⟨hg, hd⟩
      · rintro (⟨hg, hd⟩ | ⟨hd, hn⟩)
        · exact ⟨hg, fun hr ↦ hd (hR hr)⟩
        · exact ⟨hD hd, hn⟩
    have hDisj : Disjoint (bundle τ.alloc j \ D) (D \ R) := by
      apply Finset.disjoint_left.mpr
      intro g h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hExtra : bundleValue w i (D \ R) ≤ ((D \ R).card : ℝ) := by
      unfold bundleValue
      calc
        _ ≤ ∑ _ ∈ D \ R, (1 : ℝ) := Finset.sum_le_sum (fun g hg ↦
          hu i g (bundle_subset τ.alloc j (hD (Finset.mem_sdiff.mp hg).1)))
        _ = _ := by simp
    have hCard : ((D \ R).card : ℝ) ≤ (↑(prefixDeficit turn i j - k) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hR, hRcard]
      exact_mod_cast Nat.sub_le_sub_right hDcard k
    refine ⟨R, hR.trans hD, hRcard.le, max_le (Nat.cast_nonneg _) ?_⟩
    have hSum : bundleValue w i (bundle τ.alloc j \ R) =
        bundleValue w i (bundle τ.alloc j \ D) + bundleValue w i (D \ R) := by
      rw [hSplit, bundleValue, bundleValue, bundleValue, Finset.sum_union hDisj]
    rw [hSum]
    linarith [hExtra.trans hCard]

/-- For common binary valuations a maximizing prefix forces the full unpaid deficit,
regardless of the tie policy or which goods are removed. -/
theorem GreedyTrace.marked_residual_ge (i j : I) (k : ℕ) {H : Finset Good}
    (hH : H ⊆ G)
    (hMax : prefixTurnCount turn j H.card - prefixTurnCount turn i H.card =
      prefixDeficit turn i j)
    (τ : GreedyTrace G (markedWeight (I := I) H) turn) {R : Finset Good}
    (hR : R ⊆ bundle τ.alloc j) (hRcard : R.card ≤ k) :
    (↑(prefixDeficit turn i j - k) : ℝ) ≤
      max 0 (bundleValue (markedWeight H) i (bundle τ.alloc j \ R) -
        bundleValue (markedWeight H) i (bundle τ.alloc i)) := by
  by_cases hK : prefixDeficit turn i j ≤ k
  · rw [Nat.sub_eq_zero_of_le hK, Nat.cast_zero]
    exact le_max_left _ _
  have hCount : prefixTurnCount turn i H.card ≤ prefixTurnCount turn j H.card := by omega
  have hs : bundleValue (markedWeight H) i (bundle τ.alloc j \ R) +
      bundleValue (markedWeight H) i R =
      bundleValue (markedWeight H) i (bundle τ.alloc j) := by
    unfold bundleValue
    exact Finset.sum_sdiff hR
  have hb : bundleValue (markedWeight H) i R ≤ (R.card : ℝ) := by
    unfold bundleValue
    calc
      _ ≤ ∑ _ ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun g _ ↦ by
        simp only [markedWeight]
        split <;> norm_num)
      _ = _ := by simp
  have hR' : (R.card : ℝ) ≤ k := by exact_mod_cast hRcard
  apply le_trans _ (le_max_right _ _)
  rw [τ.bundleValue_marked_eq_prefixTurnCount hH i i]
  rw [τ.bundleValue_marked_eq_prefixTurnCount hH i j] at hs
  rw [Nat.cast_sub (le_of_lt (lt_of_not_ge hK)), ← hMax, Nat.cast_sub hCount]
  linarith

/-- Exact universal quantitative guarantee, expressed as an iff rather than an attained
supremum over arbitrary valuation types. -/
theorem prefixResidual_le_iff_universal (i j : I) (k : ℕ) {q : ℝ} :
    (↑(prefixDeficit turn i j - k) : ℝ) ≤ q ↔
      ∀ w : I → Good → ℝ, NonnegOn G w → (∀ a g, g ∈ G → w a g ≤ 1) →
        ∀ τ : GreedyTrace G w turn, ∃ R ⊆ bundle τ.alloc j, R.card ≤ k ∧
          max 0 (bundleValue w i (bundle τ.alloc j \ R) -
            bundleValue w i (bundle τ.alloc i)) ≤ q := by
  constructor
  · intro h w hw hu τ
    obtain ⟨R, hR, hk, hV⟩ := τ.exists_removal_residual_le hw hu i j k
    exact ⟨R, hR, hk, hV.trans h⟩
  · intro h
    obtain ⟨t, ht, hmax⟩ := exists_prefixDeficit_eq turn i j
    obtain ⟨H, hHG, hHcard⟩ := Finset.exists_subset_card_eq ht
    have hNonneg : NonnegOn G (markedWeight (I := I) H) := by
      intro a g hg
      simp only [markedWeight]
      split <;> norm_num
    have hUpper : ∀ (a : I) g, g ∈ G → markedWeight H a g ≤ 1 := by
      intro a g hg
      simp only [markedWeight]
      split <;> norm_num
    obtain ⟨τ⟩ := nonempty_greedyTrace G (markedWeight (I := I) H) turn
    obtain ⟨R, hR, hk, hV⟩ := h _ hNonneg hUpper τ
    have hmax' : prefixTurnCount turn j H.card - prefixTurnCount turn i H.card =
        prefixDeficit turn i j := by rw [hHcard, hmax]
    exact (GreedyTrace.marked_residual_ge i j k hHG hmax' τ hR hk).trans hV

end MathEconLib.FairDivision
