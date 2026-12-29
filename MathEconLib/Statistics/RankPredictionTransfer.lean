/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.ControlCompression
public import MathEconLib.ForMathlib.LinearAlgebra.Matrix.PositiveTraceBound
public import MathEconLib.Identification.Linear
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Rank-compressed prediction error transfer

For pre and post matrices A,B, uniform squared prediction-error transfer exists precisely
when a direction invisible in A is invisible in B. This is a quantitative finite-data
version of the existing EC1 algebraic criterion for point identification
(`MathEconLib.Identification.isPointIdentified_linear_iff`, #1024/#1047).

This module composes two independently verified native developments:

* GLN-05 ControlCompression at 2783d0a0834706b9f2fa208851bc855a6a8ffabb:
  select rank-many independent original columns, retaining the fitted range.
* GLN-06 PositiveTraceBound at b8945c0c357254e2b54da35be4841484c66714d5:
  compare the two positive quadratic forms by the trace of inverse-reference times comparison.

Both source modules are imported unchanged. The reduced pre Gram is invertible even when
the original Gram is singular. The certificate uses the selected original pre columns
and the same post columns, not the totalized inverse of the original singular Gram.
It need not be the smallest possible coefficient. The criterion has a restricted-direction
form, useful when the allowable weight changes lie in the simplex tangent space.
-/

@[expose] public noncomputable section

open Matrix Submodule
namespace MathEconLib.Statistics.RankPredictionTransfer

variable {m n p r : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype r]

/-- Squared Euclidean size, written without a matrix norm. -/
def outputSquare {i : Type*} [Fintype i] (x : i → ℝ) : ℝ := x ⬝ᵥ x

theorem outputSquare_nonneg {i : Type*} [Fintype i] (x : i → ℝ) :
    0 ≤ outputSquare x :=
  Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)

theorem outputSquare_eq_zero {i : Type*} [Fintype i] (x : i → ℝ) :
    outputSquare x = 0 ↔ x = 0 :=
  dotProduct_self_eq_zero

@[simp] theorem outputSquare_zero {i : Type*} [Fintype i] :
    outputSquare (0 : i → ℝ) = 0 := by simp [outputSquare]

/-- Squared matrix prediction size is the Gram quadratic form. -/
theorem gram_quadratic (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = outputSquare (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

/-- Restrict a design to chosen original columns. -/
def selected (A : Matrix m n ℝ) (pick : r → n) : Matrix m r ℝ :=
  fun i j ↦ A i (pick j)

/-- The coefficient insertion matrix: zero on unselected indices. -/
def selector [DecidableEq n] (pick : r → n) : Matrix n r ℝ :=
  fun j i ↦ if j = pick i then 1 else 0

omit [Fintype m] [Fintype r] in
/-- Choosing columns is multiplication by their selector matrix. -/
theorem mul_selector [DecidableEq n] (A : Matrix m n ℝ) (pick : r → n) :
    A * selector pick = selected A pick := by
  ext i j
  simp [Matrix.mul_apply, selector, selected, mul_ite]

/-- A column as a Euclidean-space vector, for the native control compression API. -/
def column (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (A.col j)

omit [Fintype m] in
private theorem combination_column (A : Matrix m n ℝ) (u : n → ℝ) :
    (Fintype.linearCombination ℝ (column A) u).ofLp = A *ᵥ u := by
  funext i
  simp [Fintype.linearCombination_apply, column, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Rank of the pre-design's column span, including rank zero. -/
abbrev preRank (A : Matrix m n ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (column A)))

omit [Fintype m] in
/-- The native rank-sized control selection gives an injective pre-design whose range
covers every original pre-prediction. The selected columns are original columns. -/
theorem exists_rank_columns [Finite m] (A : Matrix m n ℝ) :
    ∃ pick : Fin (preRank A) → n,
      Function.Injective pick ∧ Function.Injective (selected A pick).mulVec ∧
      ∀ x : n → ℝ, ∃ y : Fin (preRank A) → ℝ, selected A pick *ᵥ y = A *ᵥ x := by
  let := Fintype.ofFinite m
  obtain ⟨pick, hpick, hinj, hrange⟩ :=
    MathEconLib.Statistics.LinearRegression.exists_rankSized_controls (column A)
  have hcol : column (selected A pick) = column A ∘ pick := rfl
  refine ⟨pick, hpick, ?_, ?_⟩
  · intro u v huv
    apply hinj
    apply WithLp.ofLp_injective
    rw [← hcol, combination_column, combination_column]
    exact huv
  · intro x
    have hx : Fintype.linearCombination ℝ (column A) x ∈
        (Fintype.linearCombination ℝ (column A ∘ pick)).range :=
      hrange.symm ▸ LinearMap.mem_range_self _ x
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_⟩
    have he := congrArg WithLp.ofLp hy
    rw [← hcol, combination_column, combination_column] at he
    exact he

omit [Fintype n] in
private theorem gram_nonneg (A : Matrix m n ℝ) :
    (Aᵀ * A).PosSemidef := by
  have ht : Aᴴ = Aᵀ := by ext i j; rfl
  rw [← ht]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- An injective pre-design has positive definite Gram, with no full-rank requirement on
the original, uncompressed donor design. -/
theorem gram_posDef_of_injective (A : Matrix m n ℝ) (hA : Function.Injective A.mulVec) :
    (Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_nonneg A).isHermitian ?_
  intro x hx
  rw [star_trivial, gram_quadratic]
  have hne : A *ᵥ x ≠ 0 := fun hz ↦ hx (hA (hz.trans (mulVec_zero A).symm))
  exact lt_of_le_of_ne (outputSquare_nonneg _) (fun h ↦ hne ((outputSquare_eq_zero _).mp h.symm))

/-- Trace allowance on the selected columns. -/
def compressedTrace [DecidableEq r] (A : Matrix m n ℝ) (B : Matrix p n ℝ)
    (pick : r → n) : ℝ :=
  (((selected A pick)ᵀ * selected A pick)⁻¹ *
    ((selected B pick)ᵀ * selected B pick)).trace

/-- A range-covering injective column compression transfers every pre error to a post error
when the observation kernel is contained in the post kernel. -/
theorem compressed_trace_bound [DecidableEq r]
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) (pick : r → n)
    (hker : A.mulVecLin.ker ≤ B.mulVecLin.ker)
    (hinj : Function.Injective (selected A pick).mulVec)
    (hcover : ∀ x : n → ℝ, ∃ y : r → ℝ, selected A pick *ᵥ y = A *ᵥ x) :
    0 ≤ compressedTrace A B pick ∧ ∀ x : n → ℝ,
      outputSquare (B *ᵥ x) ≤ compressedTrace A B pick * outputSquare (A *ᵥ x) := by
  classical
  have hQ := gram_posDef_of_injective (selected A pick) hinj
  have hN := gram_nonneg (selected B pick)
  refine ⟨hQ.trace_inv_mul_nonneg hN, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hcover x
  let w := selector pick *ᵥ y
  have hpre : A *ᵥ w = A *ᵥ x := by
    change A *ᵥ (selector pick *ᵥ y) = _
    rw [mulVec_mulVec, mul_selector]
    exact hy
  have hk : w - x ∈ A.mulVecLin.ker := by
    simp only [LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, hpre, sub_self]
  have hb : B *ᵥ w = B *ᵥ x := by
    simpa only [map_sub, Matrix.mulVecLin_apply, sub_eq_zero] using
      LinearMap.mem_ker.mp (hker hk)
  have hpost : selected B pick *ᵥ y = B *ᵥ x := by
    rw [← mul_selector, ← mulVec_mulVec]
    exact hb
  have h := hQ.dotProduct_mulVec_le_trace_mul hN y
  rw [gram_quadratic, gram_quadratic, hpost, hy] at h
  exact h

/-- An explicit, finite trace allowance exists on a rank-sized subfamily of original columns. -/
theorem exists_rank_compressed_bound (A : Matrix m n ℝ) (B : Matrix p n ℝ)
    (hker : A.mulVecLin.ker ≤ B.mulVecLin.ker) :
    ∃ pick : Fin (preRank A) → n, Function.Injective pick ∧
      Function.Injective (selected A pick).mulVec ∧ 0 ≤ compressedTrace A B pick ∧
      ∀ x : n → ℝ,
        outputSquare (B *ᵥ x) ≤ compressedTrace A B pick * outputSquare (A *ᵥ x) := by
  obtain ⟨pick, hpick, hinj, hcover⟩ := exists_rank_columns A
  exact ⟨pick, hpick, hinj, compressed_trace_bound A B pick hker hinj hcover⟩

/-- Uniform finite squared-error transfer holds precisely when the pre-kernel is
contained in the post-kernel. No inverse of the original pre Gram is used. -/
theorem uniform_sq_error_iff_kernel (A : Matrix m n ℝ) (B : Matrix p n ℝ) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ x : n → ℝ,
      outputSquare (B *ᵥ x) ≤ c * outputSquare (A *ᵥ x)) ↔
      A.mulVecLin.ker ≤ B.mulVecLin.ker := by
  constructor
  · rintro ⟨c, _, h⟩ x hx
    have ha := LinearMap.mem_ker.mp hx
    change A *ᵥ x = 0 at ha
    have hb := h x
    rw [ha, outputSquare_zero, mul_zero] at hb
    exact LinearMap.mem_ker.mpr ((outputSquare_eq_zero _).mp
      (le_antisymm hb (outputSquare_nonneg _)))
  · intro hker
    obtain ⟨pick, _, _, hpos, h⟩ := exists_rank_compressed_bound A B hker
    exact ⟨compressedTrace A B pick, hpos, h⟩

/-- The quantitative criterion is the finite-data version of the native EC1 point
identification theorem, not a new algebraic identification criterion. -/
theorem uniform_sq_error_iff_identified (A : Matrix m n ℝ) (B : Matrix p n ℝ) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ x : n → ℝ,
      outputSquare (B *ᵥ x) ≤ c * outputSquare (A *ᵥ x)) ↔
      MathEconLib.Identification.IsPointIdentified Set.univ A.mulVecLin B.mulVecLin
        (0 : m → ℝ) := by
  rw [uniform_sq_error_iff_kernel]
  exact (MathEconLib.Identification.isPointIdentified_linear_iff _ _ _ ⟨0, by simp⟩).symm

/-- Restrict to any matrix-parametrized direction subspace. The kernel criterion
applies to the restricted pre/post maps, not necessarily the full coefficient space. -/
theorem uniform_sq_error_on_directions_iff (A : Matrix m n ℝ)
    (B : Matrix p n ℝ) (T : Matrix n r ℝ) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ T.mulVecLin.range,
      outputSquare (B *ᵥ x) ≤ c * outputSquare (A *ᵥ x)) ↔
      (A * T).mulVecLin.ker ≤ (B * T).mulVecLin.ker := by
  rw [← uniform_sq_error_iff_kernel (A * T) (B * T)]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun y ↦ ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact h _ (LinearMap.mem_range_self _ y)
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa only [Matrix.mulVecLin_apply, mulVec_mulVec] using h y

end MathEconLib.Statistics.RankPredictionTransfer
