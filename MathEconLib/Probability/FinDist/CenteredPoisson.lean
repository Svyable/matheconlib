/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Poisson
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered Poisson residual certificate

An energy lower bound on the centered subspace, not a mixing bound, controls
the error in a trial potential. The certificate remains valid for periodic
chains. Reversibility is used only to derive stationary uniqueness, and hence
existence via the existing Poisson criterion.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- The representative with zero stationary mean. -/
noncomputable def centerPayoff (μ : FinDist α) (v : α → ℝ) : α → ℝ :=
  fun i ↦ v i - μ.expect v

theorem expect_centerPayoff (μ : FinDist α) (v : α → ℝ) :
    μ.expect (centerPayoff μ v) = 0 := by
  change μ.expect (fun i ↦ v i - μ.expect v) = 0
  rw [expect_sub, expect_const, sub_self]

/-- The centered energy certificate uses the one-sided coercivity constant.
No absolute spectral gap or convergence-to-stationarity premise is needed. -/
def CenteredCoercive (μ : FinDist α) (P : α → FinDist α) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, μ.expect f = 0 →
    γ * μ.expect (fun i ↦ f i ^ 2) ≤
      μ.expect (fun i ↦ f i * (f i - (P i).expect f))

theorem centerPayoff_drift (μ : FinDist α) (P : α → FinDist α) (v : α → ℝ) (i : α) :
    (P i).expect (centerPayoff μ v) - centerPayoff μ v i =
      (P i).expect v - v i := by
  change (P i).expect (fun j ↦ v j - μ.expect v) - (v i - μ.expect v) = _
  rw [expect_sub, expect_const]
  ring

theorem centered_residual_sq_le {μ : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    (f : α → ℝ) (hf : μ.expect f = 0) :
    γ ^ 2 * μ.expect (fun i ↦ f i ^ 2) ≤
      μ.expect (fun i ↦ ((P i).expect f - f i) ^ 2) := by
  let e : α → ℝ := fun i ↦ (P i).expect f - f i
  have henergy := hc f hf
  have hev : (fun i ↦ f i * (f i - (P i).expect f)) =
      (-1 : ℝ) • (fun i ↦ f i * e i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, e]
    ring
  rw [hev, expect_smul, smul_eq_mul] at henergy
  have hsq : 0 ≤ μ.expect (fun i ↦ (e i + γ * f i) ^ 2) :=
    μ.expect_nonneg _ (fun i ↦ sq_nonneg _)
  have hpoly : (fun i ↦ (e i + γ * f i) ^ 2) =
      (fun i ↦ e i ^ 2) + (2 * γ) • (fun i ↦ f i * e i) +
        γ ^ 2 • (fun i ↦ f i ^ 2) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpoly, expect_add, expect_add, expect_smul, expect_smul, smul_eq_mul, smul_eq_mul] at hsq
  have ht := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 2 * γ by positivity)
  nlinarith only [hsq, ht]

/-- The actual trial error relative to any exact Poisson potential. -/
theorem poisson_centered_residual_sq_le {μ : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    {r vStar : α → ℝ} {g : ℝ}
    (hs : ∀ i, r i + ((P i).expect vStar - vStar i) = g) (v : α → ℝ) :
    γ ^ 2 * μ.expect (fun i ↦ centerPayoff μ (v - vStar) i ^ 2) ≤
      μ.expect (fun i ↦ (r i + ((P i).expect v - v i) - g) ^ 2) := by
  have h := centered_residual_sq_le hγ hc _ (expect_centerPayoff μ (v - vStar))
  have he : (fun i ↦ ((P i).expect (centerPayoff μ (v - vStar)) -
      centerPayoff μ (v - vStar) i) ^ 2) =
      (fun i ↦ (r i + ((P i).expect v - v i) - g) ^ 2) := by
    funext i
    rw [centerPayoff_drift]
    change ((P i).expect (fun j ↦ v j - vStar j) - (v i - vStar i)) ^ 2 = _
    rw [expect_sub]
    change ((P i).expect v - (P i).expect vStar - (v i - vStar i)) ^ 2 =
      (r i + ((P i).expect v - v i) - g) ^ 2
    rw [← hs i]
    ring
  rw [he] at h
  exact h

/-- Weighted root-mean-square version of the certificate. -/
theorem poisson_centered_residual_le {μ : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    {r vStar : α → ℝ} {g : ℝ}
    (hs : ∀ i, r i + ((P i).expect vStar - vStar i) = g) (v : α → ℝ) :
    Real.sqrt (μ.expect (fun i ↦ centerPayoff μ (v - vStar) i ^ 2)) ≤
      Real.sqrt (μ.expect (fun i ↦ (r i + ((P i).expect v - v i) - g) ^ 2)) / γ := by
  let a := μ.expect (fun i ↦ centerPayoff μ (v - vStar) i ^ 2)
  let b := μ.expect (fun i ↦ (r i + ((P i).expect v - v i) - g) ^ 2)
  have ha : 0 ≤ a := μ.expect_nonneg _ (fun i ↦ sq_nonneg _)
  have hb : 0 ≤ b := μ.expect_nonneg _ (fun i ↦ sq_nonneg _)
  have h := poisson_centered_residual_sq_le hγ hc hs v
  change γ ^ 2 * a ≤ b at h
  change Real.sqrt a ≤ Real.sqrt b / γ
  apply (le_div_iff₀ hγ).mpr
  have hx : (Real.sqrt a * γ) ^ 2 ≤ (Real.sqrt b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_comm]
    exact h
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a) hγ.le]

private theorem zero_of_expect_sq_eq_zero {μ : FinDist α}
    (hfull : ∀ i, 0 < μ.pmf i) {f : α → ℝ}
    (h : μ.expect (fun i ↦ f i ^ 2) = 0) : f = 0 := by
  rw [expect_eq_sum] at h
  simp only [smul_eq_mul] at h
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (μ.nonneg i) (sq_nonneg (f i)))).mp h
  funext i
  have hi := hh i (Finset.mem_univ i)
  have hz := (mul_eq_zero.mp hi).resolve_left (hfull i).ne'
  change f i = 0
  nlinarith

/-- Centered harmonic functions vanish on full support. -/
theorem centered_harmonic_eq_zero {μ : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hfull : ∀ i, 0 < μ.pmf i) (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    {f : α → ℝ} (hf : μ.expect f = 0) (hh : ∀ i, (P i).expect f = f i) : f = 0 := by
  have h := hc f hf
  simp only [hh, sub_self, mul_zero, expect_const] at h
  have hn := μ.expect_nonneg (fun i ↦ f i ^ 2) (fun i ↦ sq_nonneg _)
  apply zero_of_expect_sq_eq_zero hfull
  nlinarith

/-- Two exact potentials for the same reward and gain differ only by a
constant under full support and centered coercivity. -/
theorem poisson_potentials_differ_by_constant {μ : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hfull : ∀ i, 0 < μ.pmf i) (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    {r u v : α → ℝ} {g : ℝ}
    (hu : ∀ i, r i + ((P i).expect u - u i) = g)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) :
    ∃ c : ℝ, ∀ i, u i = v i + c := by
  have hh (i : α) : (P i).expect (centerPayoff μ (u - v)) =
      centerPayoff μ (u - v) i := by
    apply sub_eq_zero.mp
    rw [centerPayoff_drift]
    change (P i).expect (fun j ↦ u j - v j) - (u i - v i) = 0
    rw [expect_sub]
    linarith only [hu i, hv i]
  have hz := centered_harmonic_eq_zero hfull hγ hc (expect_centerPayoff μ (u - v)) hh
  refine ⟨μ.expect (u - v), fun i ↦ ?_⟩
  have hi := congrFun hz i
  change u i - v i - μ.expect (u - v) = 0 at hi
  linarith only [hi]

/-- Under detailed balance, another stationary law has harmonic relative density. -/
theorem stationary_density_harmonic {μ ν : FinDist α} {P : α → FinDist α}
    (hfull : ∀ i, 0 < μ.pmf i)
    (hrev : ∀ i j, μ.pmf i * (P i).pmf j = μ.pmf j * (P j).pmf i)
    (hν : finMixture ν P = ν) (i : α) :
    (P i).expect (fun j ↦ ν.pmf j / μ.pmf j) = ν.pmf i / μ.pmf i := by
  apply (eq_div_iff (hfull i).ne').mpr
  rw [expect_eq_sum, Finset.sum_mul]
  simp only [smul_eq_mul]
  calc
    (∑ j, (P i).pmf j * (ν.pmf j / μ.pmf j) * μ.pmf i) =
        ∑ j, ν.pmf j * (P j).pmf i := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        (P i).pmf j * (ν.pmf j / μ.pmf j) * μ.pmf i =
            (ν.pmf j / μ.pmf j) * (μ.pmf i * (P i).pmf j) := by ring
        _ = ν.pmf j * (P j).pmf i := by
          rw [hrev i j, ← mul_assoc, div_mul_cancel₀ _ (hfull j).ne']
    _ = ν.pmf i := by rw [← finMixture_pmf, hν]

/-- A coercive reversible chain has at most one stationary law. -/
theorem stationary_eq_of_centeredCoercive {μ ν : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hfull : ∀ i, 0 < μ.pmf i) (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    (hrev : ∀ i j, μ.pmf i * (P i).pmf j = μ.pmf j * (P j).pmf i)
    (hν : finMixture ν P = ν) : ν = μ := by
  let d : α → ℝ := fun i ↦ ν.pmf i / μ.pmf i
  have hm : μ.expect d = 1 := by
    rw [expect_eq_sum]
    simp only [smul_eq_mul, d]
    calc
      (∑ i, μ.pmf i * (ν.pmf i / μ.pmf i)) = ∑ i, ν.pmf i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm, div_mul_cancel₀ _ (hfull i).ne']
      _ = 1 := ν.sum_one
  have hzero := centered_harmonic_eq_zero hfull hγ hc (expect_centerPayoff μ d)
    (fun i ↦ sub_eq_zero.mp ((centerPayoff_drift μ P d i).trans
      (sub_eq_zero.mpr (stationary_density_harmonic hfull hrev hν i))))
  apply FinDist.ext
  intro i
  have hi := congrFun hzero i
  change d i - μ.expect d = 0 at hi
  rw [hm] at hi
  change ν.pmf i / μ.pmf i - 1 = 0 at hi
  have he : ν.pmf i / μ.pmf i = 1 := by linarith
  exact (div_eq_iff (hfull i).ne').mp he |>.trans (one_mul _)

/-- Reuse the Poisson criterion to obtain an exact centered solution. -/
theorem exists_centered_poisson_of_coercive {μ : FinDist α} {P : α → FinDist α} {γ : ℝ}
    (hμ : finMixture μ P = μ) (hfull : ∀ i, 0 < μ.pmf i)
    (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    (hrev : ∀ i j, μ.pmf i * (P i).pmf j = μ.pmf j * (P j).pmf i)
    (r : α → ℝ) :
    ∃ v : α → ℝ, μ.expect v = 0 ∧ ∀ i, r i + ((P i).expect v - v i) = μ.expect r := by
  obtain ⟨v,hv⟩ := exists_poisson_of_unique_stationary hμ
    (fun ν ξ hν hξ ↦ (stationary_eq_of_centeredCoercive hfull hγ hc hrev hν).trans
      (stationary_eq_of_centeredCoercive hfull hγ hc hrev hξ).symm) r
  exact ⟨centerPayoff μ v, expect_centerPayoff μ v, fun i ↦ by
    rw [centerPayoff_drift, hv i]⟩

end MathEconLib.Probability.FinDist

end
