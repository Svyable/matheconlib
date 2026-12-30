/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.SpreadContraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Componentwise a posteriori error certificates

An optional client of Feng Lin's spread contraction system (MathEconLib #1971,
reviewed at 578a6d65). The finite positive-matrix comparison is a classical
Perov-type argument; no novelty is claimed. This companion does not alter
the source module or its public API.

A nonnegative coupling matrix `B` and positive weights `w` with
`Bw ≤ θw`, `θ < 1`, imply that every supersolution of the residual
inequality is an upper bound on every subsolution. In the spread setting a
certificate `u` can retain heterogeneous errors rather than collapsing to a
single weighted maximum. The nonnegativity of `u` is not needed for the
abstract comparison; a nonnegative candidate is the natural error certificate.
-/

public section

open MathEconLib.BirkhoffHopf

namespace MathEconLib.SpreadContraction

variable {H : Type*} [Fintype H]

/-- Compare a componentwise subsolution and supersolution of the same
affine nonnegative contraction. No matrix inversion or spectral-radius
computation is required. -/
theorem le_of_residual_certificate {B : H → H → ℝ} {w e r u : H → ℝ} {θ : ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hw : ∀ i, 0 < w i)
    (hBw : ∀ i, ∑ j, B i j * w j ≤ θ * w i) (hθ : θ < 1)
    (he : ∀ i, e i ≤ r i + ∑ j, B i j * e j)
    (hu : ∀ i, r i + ∑ j, B i j * u j ≤ u i) (k : H) : e k ≤ u k := by
  classical
  by_contra hk
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ (e j - u j) / w j) ⟨k, Finset.mem_univ k⟩
  set M := (e m - u m) / w m with hM
  have hMpos : 0 < M :=
    (div_pos (sub_pos.mpr (lt_of_not_ge hk)) (hw k)).trans_le (hm k (Finset.mem_univ k))
  have all (j : H) : e j - u j ≤ w j * M := by
    rw [mul_comm, ← div_le_iff₀ (hw j)]
    exact hm j (Finset.mem_univ j)
  have hEq : w m * M = e m - u m := by
    rw [hM, mul_div_cancel₀ _ (hw m).ne']
  have hdiff : e m - u m ≤ ∑ j, B m j * (e j - u j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [he m, hu m]
  have hbound : e m - u m ≤ θ * w m * M := calc
    _ ≤ ∑ j, B m j * (e j - u j) := hdiff
    _ ≤ ∑ j, B m j * (w j * M) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (all j) (hB m j)
    _ = (∑ j, B m j * w j) * M := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ ≤ θ * w m * M := mul_le_mul_of_nonneg_right (hBw m) hMpos.le
  have hstrict : θ * w m * M < w m * M := by
    simpa only [one_mul, mul_assoc] using
      mul_lt_mul_of_pos_right hθ (mul_pos (hw m) hMpos)
  rw [← hEq] at hbound
  exact (not_lt_of_ge hbound) hstrict

section System

variable {S : H → Type*} {D : ∀ k, Set (S k → ℝ)}
  {F : (∀ k, S k → ℝ) → ∀ k, S k → ℝ} {B : H → H → ℝ}
  {w u : H → ℝ} {θ : ℝ}

/-- The arbitrary residual supersolution gives an error guarantee for each
unknown separately, under the same bounded-domain hypotheses as the scalar
stopping rule in the original module. -/
theorem spread_sub_le_residual_certificate
    (hD : ∀ k, ∀ v ∈ D k, Bornology.IsBounded (Set.range v))
    (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    (hB : ∀ k l, 0 ≤ B k l) (hw : ∀ k, 0 < w k)
    (hBw : ∀ k, ∑ l, B k l * w l ≤ θ * w k) (hθ : θ < 1)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l))
    {z : ∀ k, S k → ℝ} (hz : ∀ k, z k ∈ D k)
    {c : H → ℝ} (hc : ∀ k s, F z k s = z k s + c k)
    {v : ∀ k, S k → ℝ} (hv : ∀ k, v k ∈ D k)
    (hu : ∀ k, spread (F v k - v k) + ∑ l, B k l * u l ≤ u k)
    (k : H) : spread (v k - z k) ≤ u k := by
  apply le_of_residual_certificate (e := fun i ↦ spread (v i - z i))
    (r := fun i ↦ spread (F v i - v i)) hB hw hBw hθ _ hu k
  intro i
  have t := spread_sub_le_add
    (isBounded_range_sub (hD i _ (hv i)) (hD i _ (hF _ hv i)))
    (isBounded_range_sub (hD i _ (hF _ hv i)) (hD i _ (hz i)))
  rw [spread_sub_comm (v i) (F v i)] at t
  have hs : spread (F v i - F z i) = spread (F v i - z i) := by
    rw [← spread_add_const (F v i - z i) (-c i)]
    congr 1
    funext s
    simp only [Pi.sub_apply, hc]
    ring
  have hh := h v z hv hz i
  rw [hs] at hh
  linarith

end System

section TwoBlock

/-- Half of the second block affects the first; neither block has self-feedback. -/
noncomputable def twoBlockB (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then 1 / 2 else 0

/-- The residual is zero in the first block and one in the second. -/
noncomputable def twoBlockResidual (i : Fin 2) : ℝ :=
  if i = 0 then 0 else 1

/-- The exact error envelope obtained from the componentwise certificate. -/
noncomputable def twoBlockCertificate (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 2 else 1

/-- The proposed vector certificate is an exact nonnegative solution of
`u = r + Bu` and lies strictly below the coarse bound 2 in both blocks. -/
theorem twoBlock_certificate_exact :
    (∀ i, 0 ≤ twoBlockCertificate i) ∧
    (∀ i, twoBlockResidual i + ∑ j, twoBlockB i j * twoBlockCertificate j =
      twoBlockCertificate i) ∧
    (∀ i, twoBlockCertificate i < 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [twoBlockCertificate]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, twoBlockResidual, twoBlockB,
      twoBlockCertificate]
  · intro i; fin_cases i <;> norm_num [twoBlockCertificate]

/-- Every residual subsolution in the two-block example lies below the
attaining vector `(1/2,1)`; the uniform-weight residual rule gives 2. -/
theorem twoBlock_certificate_bounds (e : Fin 2 → ℝ)
    (he : ∀ i, e i ≤ twoBlockResidual i + ∑ j, twoBlockB i j * e j) :
    (∀ i, e i ≤ twoBlockCertificate i) ∧ ((1 : ℝ) / (1 - 1 / 2) = 2) := by
  refine ⟨?_, by norm_num⟩
  intro i
  exact le_of_residual_certificate (B := twoBlockB) (w := fun _ ↦ 1) (θ := 1 / 2)
    (fun k l ↦ by fin_cases k <;> fin_cases l <;> norm_num [twoBlockB])
    (fun _ ↦ by norm_num)
    (fun k ↦ by fin_cases k <;> norm_num [Fin.sum_univ_two, twoBlockB])
    (by norm_num) he (fun k ↦ (twoBlock_certificate_exact.2.1 k).le) i

end TwoBlock

end MathEconLib.SpreadContraction
