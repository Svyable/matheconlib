/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.BalancedRotations

/-!
# Exact order-three balanced rotation lotteries

Three workers, periods and projects have twelve complete rotations. Their affine
coordinate families give an explicit finite criterion for prescribed marginal
tables, including tables with zero entries. This is a separate specialization
from Emma Vine's even-order interior bound, using her Latin-square carrier at
`1c34ac9f98e24d4dc28f9fb3ab5b3979ed467dda` (Apache-2.0).
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability Finset

namespace MathEconLib.Matching.OrderThree

/-- The two nonzero row coefficients, each occurring in two families. -/
def rowSlope (s : Fin 4) : Fin 3 := if s.val < 2 then 1 else 2

/-- The two nonzero column coefficients. -/
def colSlope (s : Fin 4) : Fin 3 := if s.val % 2 = 0 then 1 else 2

/-- The affine Latin square specified by a slope family and intercept. -/
def affine (z : Fin 4 × Fin 3) (i j : Fin 3) : Fin 3 :=
  rowSlope z.1 * i + colSlope z.1 * j + z.2

/-- For each cell and symbol, exactly one intercept in a slope family fits. -/
def intercept (s : Fin 4) (i j k : Fin 3) : Fin 3 :=
  k + 2 * rowSlope s * i + 2 * colSlope s * j

theorem affine_isLatin : ∀ z, Marginals.IsLatin (affine z) := by decide

theorem affine_eq_iff : ∀ (s : Fin 4) (c i j k : Fin 3),
    affine (s, c) i j = k ↔ c = intercept s i j k := by decide

theorem affine_injective : Function.Injective affine := by decide

private theorem third_of_distinct : ∀ a b c : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → c = -a - b := by decide

/-- Any Latin array is determined by its top-left two-by-two subarray. -/
def complete (a b c d : Fin 3) (i j : Fin 3) : Fin 3 :=
  ![![a, b, -a-b], ![c, d, -c-d], ![-a-c, -b-d, -(-a-c)-(-b-d)]] i j

private theorem complete_classification : ∀ a b c d : Fin 3,
    Marginals.IsLatin (complete a b c d) →
      ∃ z : Fin 4 × Fin 3, affine z = complete a b c d := by decide

theorem exists_affine (L : Marginals.LatinSquare 3) :
    ∃ z : Fin 4 × Fin 3, affine z = L.1 := by
  have row (i : Fin 3) : L.1 i 2 = -L.1 i 0 - L.1 i 1 :=
    third_of_distinct _ _ _
      (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) ((L.2.1 i).1 h))
      (fun h ↦ (by decide : (0 : Fin 3) ≠ 2) ((L.2.1 i).1 h))
      (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) ((L.2.1 i).1 h))
  have col (j : Fin 3) : L.1 2 j = -L.1 0 j - L.1 1 j :=
    third_of_distinct _ _ _
      (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) ((L.2.2 j).1 h))
      (fun h ↦ (by decide : (0 : Fin 3) ≠ 2) ((L.2.2 j).1 h))
      (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) ((L.2.2 j).1 h))
  have he : complete (L.1 0 0) (L.1 0 1) (L.1 1 0) (L.1 1 1) = L.1 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [complete, row, col]
  obtain ⟨z, hz⟩ := complete_classification (L.1 0 0) (L.1 0 1) (L.1 1 0) (L.1 1 1)
    (by rw [he]; exact L.2)
  exact ⟨z, hz.trans he⟩

/-- The twelve coordinates label exactly the states of the existing lottery. -/
def affineEquiv : (Fin 4 × Fin 3) ≃ Marginals.LatinSquare 3 :=
  Equiv.ofBijective (fun z ↦ ⟨affine z, affine_isLatin z⟩) ⟨
    fun _ _ h ↦ affine_injective (congrArg Subtype.val h),
    fun L ↦ by
      obtain ⟨z, hz⟩ := exists_affine L
      exact ⟨z, Subtype.ext hz⟩⟩

/-- A table expressed in affine lottery coordinates. -/
def tableOf (p : (Fin 4 × Fin 3) → ℝ) (i j k : Fin 3) : ℝ :=
  ∑ s : Fin 4, p (s, intercept s i j k)

/-- The table obtained from native FinDist agrees with the affine coordinates. -/
theorem marginal_eq_tableOf (d : FinDist (Marginals.LatinSquare 3)) (i j k : Fin 3) :
    rotationMarginal d i j k = tableOf (fun z ↦ d.pmf (affineEquiv z)) i j k := by
  unfold rotationMarginal tableOf
  rw [Finset.sum_filter, ← Equiv.sum_comp affineEquiv]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  change (∑ x : Fin 3, if affine (s, x) i j = k then d.pmf (affineEquiv (s, x)) else 0) = _
  simp [affine_eq_iff]

/-- Normalized overlap with the affine rotation of the specified family. -/
def overlap (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 4) (c : Fin 3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, w i j (affine (s, c) i j)) / 9

set_option maxHeartbeats 3000000 in
-- Twenty-seven finite linear identities share the line-sum equations.
/-- The overlap coordinates recover any balanced table, not just a mixture of
complete rotations. This is an identity on the eight-dimensional affine space. -/
theorem recover (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (h : Marginals.Full.Tristochastic w)
    (i j k : Fin 3) :
    w i j k = (∑ s : Fin 4, overlap w s (intercept s i j k)) - 1 := by
  have h000 := h.symbol 0 0
  have h100 := h.column 0 0
  have h200 := h.row 0 0
  have h001 := h.symbol 0 1
  have h101 := h.column 0 1
  have h201 := h.row 0 1
  have h002 := h.symbol 0 2
  have h102 := h.column 0 2
  have h202 := h.row 0 2
  have h010 := h.symbol 1 0
  have h110 := h.column 1 0
  have h210 := h.row 1 0
  have h011 := h.symbol 1 1
  have h111 := h.column 1 1
  have h211 := h.row 1 1
  have h012 := h.symbol 1 2
  have h112 := h.column 1 2
  have h212 := h.row 1 2
  have h020 := h.symbol 2 0
  have h120 := h.column 2 0
  have h220 := h.row 2 0
  have h021 := h.symbol 2 1
  have h121 := h.column 2 1
  have h221 := h.row 2 1
  have h022 := h.symbol 2 2
  have h122 := h.column 2 2
  have h222 := h.row 2 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [overlap, affine, intercept, rowSlope, colSlope,
      Fin.sum_univ_four, Fin.sum_univ_three] at * <;> linarith

/-- Each overlap family sums to one when cells have unit symbol sum. -/
theorem overlap_sum (w : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h : Marginals.Full.Tristochastic w) (s : Fin 4) :
    ∑ c : Fin 3, overlap w s c = 1 := by
  have h00 := h.symbol 0 0
  have h01 := h.symbol 0 1
  have h02 := h.symbol 0 2
  have h10 := h.symbol 1 0
  have h11 := h.symbol 1 1
  have h12 := h.symbol 1 2
  have h20 := h.symbol 2 0
  have h21 := h.symbol 2 1
  have h22 := h.symbol 2 2
  fin_cases s <;>
    norm_num [overlap, affine, rowSlope, colSlope, Fin.sum_univ_three] at * <;> linarith

set_option maxHeartbeats 2000000 in
-- The twelve finite overlap identities expand nine assignments each.
/-- Different affine slope classes agree in three of nine cells; equal classes
with different intercepts are disjoint. Hence the overlap is the state's
own mass plus one third of the mass carried by all other classes. -/
theorem overlap_tableOf (p : (Fin 4 × Fin 3) → ℝ)
    (hp : (∑ s : Fin 4, ∑ c : Fin 3, p (s, c)) = 1) (s : Fin 4) (c : Fin 3) :
    overlap (tableOf p) s c = p (s, c) + (1 - ∑ x : Fin 3, p (s, x)) / 3 := by
  fin_cases s <;> fin_cases c <;>
    norm_num [overlap, tableOf, affine, intercept, rowSlope, colSlope,
      Fin.sum_univ_three, Fin.sum_univ_four] at * <;> linarith

/-- Smallest overlap in a slope class. -/
def leastOverlap (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 4) : ℝ :=
  min (overlap w s 0) (min (overlap w s 1) (overlap w s 2))

theorem leastOverlap_le (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 4) (c : Fin 3) :
    leastOverlap w s ≤ overlap w s c := by
  fin_cases c
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem exists_leastOverlap (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 4) :
    ∃ c : Fin 3, overlap w s c = leastOverlap w s := by
  unfold leastOverlap
  by_cases h0 : overlap w s 0 ≤ min (overlap w s 1) (overlap w s 2)
  · exact ⟨0, (min_eq_left h0).symm⟩
  rw [min_eq_right (le_of_not_ge h0)]
  by_cases h1 : overlap w s 1 ≤ overlap w s 2
  · exact ⟨1, (min_eq_left h1).symm⟩
  · exact ⟨2, (min_eq_right (le_of_not_ge h1)).symm⟩

/-- Exact characterization of the order-three lottery polytope by four
class minima (equivalently, 81 affine inequalities). No nonnegativity
assumption on the reported table is needed for the sufficient direction. -/
theorem exists_lottery_iff (w : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h : Marginals.Full.Tristochastic w) :
    (∃ d : FinDist (Marginals.LatinSquare 3), ∀ i j k, rotationMarginal d i j k = w i j k) ↔
      1 ≤ ∑ s : Fin 4, leastOverlap w s := by
  constructor
  · rintro ⟨d, hd⟩
    let p : Fin 4 × Fin 3 → ℝ := fun z ↦ d.pmf (affineEquiv z)
    have hp : (∑ s : Fin 4, ∑ c : Fin 3, p (s,c)) = 1 := by
      rw [← Fintype.sum_prod_type]
      change (∑ z, d.pmf (affineEquiv z)) = 1
      rw [Equiv.sum_comp, d.sum_one]
    have hw : tableOf p = w := by
      funext i j k
      exact (marginal_eq_tableOf d i j k).symm.trans (hd i j k)
    have hmin (s : Fin 4) : (1 - ∑ c : Fin 3, p (s,c)) / 3 ≤ leastOverlap w s := by
      obtain ⟨c, hc⟩ := exists_leastOverlap w s
      rw [← hc, ← hw, overlap_tableOf p hp]
      have hn : 0 ≤ p (s,c) := d.nonneg _
      linarith
    have hs : (∑ s : Fin 4, (1 - ∑ c : Fin 3, p (s,c)) / 3) ≤
        ∑ s : Fin 4, leastOverlap w s := sum_le_sum (fun s _ ↦ hmin s)
    simp only [Fin.sum_univ_four, Fin.sum_univ_three] at hp hs ⊢
    linarith only [hp, hs]
  · intro hmin
    let extra : ℝ := ((∑ s : Fin 4, leastOverlap w s) - 1) / 4
    let p : Fin 4 × Fin 3 → ℝ := fun z ↦ overlap w z.1 z.2 - leastOverlap w z.1 + extra
    have hn (z : Fin 4 × Fin 3) : 0 ≤ p z := by
      dsimp [p, extra]
      have hh := leastOverlap_le w z.1 z.2
      linarith
    have hs : (∑ s : Fin 4, ∑ c : Fin 3, p (s,c)) = 1 := by
      simp only [p, sum_add_distrib, sum_sub_distrib, overlap_sum w h, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp [extra]
      rw [← mul_sum]
      ring
    let d : FinDist (Marginals.LatinSquare 3) :=
      ⟨fun L ↦ p (affineEquiv.symm L), fun L ↦ hn _, by
        rw [Equiv.sum_comp, Fintype.sum_prod_type]
        exact hs⟩
    refine ⟨d, fun i j k ↦ ?_⟩
    rw [marginal_eq_tableOf]
    change tableOf (fun z ↦ p (affineEquiv.symm (affineEquiv z))) i j k = w i j k
    simp only [Equiv.symm_apply_apply]
    rw [recover w h i j k]
    simp only [tableOf, p, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    dsimp [extra]
    ring

end MathEconLib.Matching.OrderThree
