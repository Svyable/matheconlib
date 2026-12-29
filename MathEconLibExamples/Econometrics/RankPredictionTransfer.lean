/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.RankPredictionTransfer
public import MathEconLibExamples.Econometrics.PositiveTraceTransfer
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Rank-compressed weighted-grid prediction certificate

Victor H. Aguiar's #1393 (b0d97d97748ec30d21a662e2fc362e4e55b80dce)
`QuantileCertificate.fit_distance_le_gap` supplies the exact finite pre-prediction
error allowance. His `post_bound` uses an affine approximation of the post donor values.
This independent client instead uses the quantitative kernel certificate on the actual
weighted pre/post matrices, with original-column compression. It reduces to the same
native FinDist distance expression as #1393.

The original pre Gram may be singular. The post Gram is evaluated only on the rank-sized
selected pre columns. The positive examples preserve prediction under redundant columns;
the negative example is invisible before treatment but visible after treatment.
No causal identification claim, floating-point calibration or integration into the
pending #1393 branch is made.
-/

@[expose] public noncomputable section

open Matrix MathEconLib.Probability
open MathEconLib.Statistics.RankPredictionTransfer
open MathEconLib.Examples.Econometrics.PositiveTraceTransfer
namespace MathEconLib.Examples.Econometrics.RankPredictionTransfer

variable {C K L R : Type*} [Fintype C] [Fintype K] [Fintype L] [Fintype R]
  [DecidableEq C] [DecidableEq K] [DecidableEq L] [DecidableEq R]

/-- Grid rows rescaled by the square-root probability mass of each rank. -/
def weightedRows (μ : FinDist K) (z : C → K → ℝ) : Matrix K C ℝ :=
  fun k c ↦ Real.sqrt (μ.pmf k) * z c k

omit [Fintype C] [DecidableEq C] in
/-- The square-root weighted design has the native GLN-06 weighted Gram. -/
theorem weightedRows_gram (μ : FinDist K) (z : C → K → ℝ) :
    (weightedRows μ z)ᵀ * weightedRows μ z = weightedGram μ z := by
  let Z : Matrix K C ℝ := fun k c ↦ z c k
  ext i j
  have hdiag (c : C) (k : K) :
      (Zᵀ * Matrix.diagonal μ.pmf) c k = z c k * μ.pmf k := by
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Z]
  change ((weightedRows μ z)ᵀ * weightedRows μ z) i j =
    ((Zᵀ * Matrix.diagonal μ.pmf) * Z) i j
  calc
    _ = ∑ k, weightedRows μ z k i * weightedRows μ z k j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ k, (z i k * μ.pmf k) * z j k := by
      apply Finset.sum_congr rfl
      intro k _
      change (Real.sqrt (μ.pmf k) * z i k) * (Real.sqrt (μ.pmf k) * z j k) = _
      calc
        _ = (z i k * (Real.sqrt (μ.pmf k) * Real.sqrt (μ.pmf k))) * z j k := by ring
        _ = _ := by rw [Real.mul_self_sqrt (μ.nonneg k)]
    _ = _ := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp [hdiag, Z]

omit [DecidableEq C] [DecidableEq K] in
/-- Use the existing GLN-06 weighted Gram distance identity. -/
theorem weightedRows_distance (μ : FinDist K) (z : C → K → ℝ) (u v : FinDist C) :
    outputSquare (weightedRows μ z *ᵥ (fun c ↦ u.pmf c - v.pmf c)) =
      ∑ k, μ.pmf k * (u.expect (fun c ↦ z c k) - v.expect (fun c ↦ z c k)) ^ 2 := by
  classical
  rw [← gram_quadratic, weightedRows_gram]
  exact weightedGram_distance μ z u v

omit [DecidableEq C] [DecidableEq K] [DecidableEq L] in
/-- On an estimable post design, the exact pre-fit gap in #1393 controls the full post grid.
The finite multiplier is calculated using a rank-sized subfamily of original donor columns. -/
theorem post_gap_rank_compressed (μ : FinDist K) (ν : FinDist L)
    (x : C → K → ℝ) (z : C → L → ℝ)
    (hker : (weightedRows μ x).mulVecLin.ker ≤ (weightedRows ν z).mulVecLin.ker) :
    ∃ pick : Fin (preRank (weightedRows μ x)) → C,
      Function.Injective pick ∧ 0 ≤ compressedTrace (weightedRows μ x) (weightedRows ν z) pick ∧
      ∀ (u v : FinDist C) (gap : ℝ),
        (∑ k, μ.pmf k * (u.expect (fun c ↦ x c k) - v.expect (fun c ↦ x c k)) ^ 2 ≤ gap) →
        ∑ l, ν.pmf l * (u.expect (fun c ↦ z c l) - v.expect (fun c ↦ z c l)) ^ 2 ≤
          compressedTrace (weightedRows μ x) (weightedRows ν z) pick * gap := by
  classical
  obtain ⟨pick, hpick, _, hnonneg, hbound⟩ :=
    exists_rank_compressed_bound (weightedRows μ x) (weightedRows ν z) hker
  refine ⟨pick, hpick, hnonneg, fun u v gap hgap ↦ ?_⟩
  have h := hbound (fun c ↦ u.pmf c - v.pmf c)
  rw [weightedRows_distance ν z u v, weightedRows_distance μ x u v] at h
  exact h.trans (mul_le_mul_of_nonneg_left hgap hnonneg)

omit [DecidableEq C] [DecidableEq K] [DecidableEq L] [DecidableEq R] in
/-- A weaker criterion suffices when the weight difference has zero total mass.
T may be any parametrization of the zero-sum tangent space; the kernel test is imposed
on A*T and B*T, not on the full original donor coefficient domain. -/
theorem post_gap_on_simplex_directions (μ : FinDist K) (ν : FinDist L)
    (x : C → K → ℝ) (z : C → L → ℝ) (T : Matrix C R ℝ)
    (hT : ∀ d : C → ℝ, (∑ c, d c) = 0 → d ∈ T.mulVecLin.range)
    (hker : (weightedRows μ x * T).mulVecLin.ker ≤ (weightedRows ν z * T).mulVecLin.ker) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (u v : FinDist C) (gap : ℝ),
      (∑ k, μ.pmf k * (u.expect (fun c ↦ x c k) - v.expect (fun c ↦ x c k)) ^ 2 ≤ gap) →
      ∑ l, ν.pmf l * (u.expect (fun c ↦ z c l) - v.expect (fun c ↦ z c l)) ^ 2 ≤ c * gap := by
  classical
  obtain ⟨c, hc, hbound⟩ := (uniform_sq_error_on_directions_iff
    (weightedRows μ x) (weightedRows ν z) T).mpr hker
  refine ⟨c, hc, fun u v gap hgap ↦ ?_⟩
  have hsum : ∑ j, (u.pmf j - v.pmf j) = 0 := by
    rw [Finset.sum_sub_distrib, u.sum_one, v.sum_one, sub_self]
  have h := hbound (fun j ↦ u.pmf j - v.pmf j) (hT _ hsum)
  rw [weightedRows_distance ν z u v, weightedRows_distance μ x u v] at h
  exact h.trans (mul_le_mul_of_nonneg_left hgap hc)

/-- Two indistinguishable pre-period donors. -/
def duplicatePre : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- The same redundancy in post-period predictions, at twice the scale. -/
def duplicatePost : Matrix (Fin 1) (Fin 2) ℝ := !![2, 2]

/-- Post-period differences are consistently double the pre-period differences even with
redundant columns. The explicit coefficient four is attainable on a nonzero direction. -/
theorem redundant_positive_exact (v : Fin 2 → ℝ) :
    outputSquare (duplicatePost *ᵥ v) = 4 * outputSquare (duplicatePre *ᵥ v) := by
  simp [outputSquare, duplicatePre, duplicatePost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The original pre-design is singular, but the post kernel condition holds. -/
theorem redundant_kernel :
    duplicatePre.mulVecLin.ker ≤ duplicatePost.mulVecLin.ker := by
  intro v hv
  have h := redundant_positive_exact v
  have hv' := LinearMap.mem_ker.mp hv
  change duplicatePre *ᵥ v = 0 at hv'
  rw [hv', outputSquare_zero, mul_zero] at h
  exact LinearMap.mem_ker.mpr ((outputSquare_eq_zero _).mp h)

/-- A different post design destroys estimability of the zero-sum donor difference. -/
def visiblePost : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

/-- A simplex-tangent difference is zero in the pre grid and nonzero in the post grid. -/
theorem invisible_pre_visible_post :
    (∑ i, (![1, -1] : Fin 2 → ℝ) i) = 0 ∧
      outputSquare (duplicatePre *ᵥ ![1, -1]) = 0 ∧
      outputSquare (visiblePost *ᵥ ![1, -1]) = 4 := by
  norm_num [outputSquare, duplicatePre, visiblePost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- No finite multiplier can bound the post error on all directions for the negative control. -/
theorem invisible_direction_no_uniform_bound :
    ¬ ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Fin 2 → ℝ,
      outputSquare (visiblePost *ᵥ x) ≤ c * outputSquare (duplicatePre *ᵥ x) := by
  intro h
  obtain ⟨c, _, hc⟩ := h
  have hbad := hc (![1, -1] : Fin 2 → ℝ)
  rw [invisible_pre_visible_post.2.1, invisible_pre_visible_post.2.2, mul_zero] at hbad
  norm_num at hbad

end MathEconLib.Examples.Econometrics.RankPredictionTransfer
