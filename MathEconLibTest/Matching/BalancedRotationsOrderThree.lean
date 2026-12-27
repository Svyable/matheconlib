/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Sharp order-three realization along the fractional obstruction ray
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Matching Finset
open MathEconLib.Matching.OrderThree

namespace MathEconLibTest.OrderThree

/-- Same obstruction as the parent module's finite control. -/
def threeNumerator (i j k : Fin 3) : ℕ :=
  if i = 0 ∧ j = 0 then if k = 0 then 2 else 0
  else if i = 0 ∨ j = 0 then if k = 0 then 0 else 1
  else if k = 0 then 1
  else if (i = j ∧ k = 1) ∨ (i ≠ j ∧ k = 2) then 1 else 0

noncomputable def threeTable (i j k : Fin 3) : ℝ := threeNumerator i j k / 2

theorem threeTable_nonneg (i j k : Fin 3) : 0 ≤ threeTable i j k := by
  unfold threeTable
  positivity

/-- A convex interpolation from the uniform assignment to the fractional
balanced obstruction of the preceding public test. -/
noncomputable def ray (t : ℝ) (i j k : Fin 3) : ℝ :=
  (1 - t) / 3 + t * threeTable i j k

theorem ray_balanced (t : ℝ) : Marginals.Full.Tristochastic (ray t) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ray, threeTable, threeNumerator, Fin.sum_univ_three] <;> ring
  · intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [ray, threeTable, threeNumerator, Fin.sum_univ_three] <;> ring
  · intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [ray, threeTable, threeNumerator, Fin.sum_univ_three] <;> ring

theorem ray_leastOverlap (t : ℝ) (ht : 0 ≤ t) (s : Fin 4) :
    leastOverlap (ray t) s = 1 / 3 - t / 6 := by
  have lower (c : Fin 3) : 1 / 3 - t / 6 ≤ overlap (ray t) s c := by
    fin_cases s <;> fin_cases c <;>
      norm_num [overlap, ray, threeTable, threeNumerator, affine, rowSlope, colSlope,
        Fin.sum_univ_three] <;> linarith only [ht]
  have attained : ∃ c : Fin 3, overlap (ray t) s c = 1 / 3 - t / 6 := by
    fin_cases s
    · refine ⟨1, ?_⟩
      norm_num [overlap, ray, threeTable, threeNumerator, affine, rowSlope, colSlope,
        Fin.sum_univ_three]
      ring
    · refine ⟨2, ?_⟩
      norm_num [overlap, ray, threeTable, threeNumerator, affine, rowSlope, colSlope,
        Fin.sum_univ_three]
      ring
    · refine ⟨2, ?_⟩
      norm_num [overlap, ray, threeTable, threeNumerator, affine, rowSlope, colSlope,
        Fin.sum_univ_three]
      ring
    · refine ⟨1, ?_⟩
      norm_num [overlap, ray, threeTable, threeNumerator, affine, rowSlope, colSlope,
        Fin.sum_univ_three]
      ring
  obtain ⟨c, hc⟩ := attained
  exact le_antisymm ((leastOverlap_le _ s c).trans (le_of_eq hc))
    (le_min (lower 0) (le_min (lower 1) (lower 2)))

/-- The endpoint 1/2 is included, and every larger nonnegative ray parameter
is impossible. In particular, positive table entries alone cannot imply realizability. -/
theorem ray_realizable_iff_half (t : ℝ) (ht : 0 ≤ t) :
    (∃ d : FinDist (Marginals.LatinSquare 3), ∀ i j k, rotationMarginal d i j k = ray t i j k) ↔
      t ≤ 1 / 2 := by
  rw [exists_lottery_iff _ (ray_balanced t)]
  simp_rw [ray_leastOverlap t ht]
  norm_num [Fin.sum_univ_four]
  constructor <;> intro hh <;> linarith

theorem ray_strict_positive (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (i j k : Fin 3) :
    0 < ray t i j k := by
  unfold ray
  have h1 : 0 < (1 - t) / 3 := by linarith
  exact add_pos_of_pos_of_nonneg h1 (mul_nonneg ht (threeTable_nonneg i j k))

theorem ray_half_attains :
    ∃ d : FinDist (Marginals.LatinSquare 3),
      ∀ i j k, rotationMarginal d i j k = ray (1 / 2) i j k :=
  (ray_realizable_iff_half _ (by norm_num)).2 le_rfl

theorem ray_three_quarters_obstruction :
    (∀ i j k, 0 < ray (3 / 4) i j k) ∧
      ¬ ∃ d : FinDist (Marginals.LatinSquare 3), ∀ i j k,
        rotationMarginal d i j k = ray (3 / 4) i j k := by
  refine ⟨fun i j k ↦ ray_strict_positive _ (by norm_num) (by norm_num) i j k, ?_⟩
  rw [ray_realizable_iff_half _ (by norm_num)]
  norm_num

#print axioms affine_isLatin
#print axioms exists_affine
#print axioms affineEquiv
#print axioms marginal_eq_tableOf
#print axioms recover
#print axioms overlap_sum
#print axioms overlap_tableOf
#print axioms exists_lottery_iff
#print axioms ray_realizable_iff_half
#print axioms ray_half_attains
#print axioms ray_three_quarters_obstruction

end MathEconLibTest.OrderThree
