/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ZeroVariance
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# A residual certificate for the finite Poisson equation

Let `μ` be a stationary law of a finite chain `P` and let `v` solve the Poisson equation
`r i + ((P i).expect v - v i) = g`. A trial pair `(w, g')` leaves the defect
`ρ i = r i + ((P i).expect w - w i) - g'`. This file prices the error of the trial pair from the
defect alone, with no mixing hypothesis.

* The gain error is exact: `μ.expect ρ = g - g'`.
* The potential error is controlled by the centred defect. If the centred Dirichlet form is
  coercive, `γ ‖f‖² ≤ 𝓔(f)` for every `μ`-centred `f`, then
  `γ² ‖(w - v) - μ(w - v)‖² ≤ ‖ρ - μ ρ‖²` in `L²(μ)`.

The Dirichlet form `𝓔(f) = ½ ∑ᵢ μᵢ ∑ⱼ Pᵢⱼ (fⱼ - fᵢ)²` equals `⟨(I - P) f, f⟩_μ` for every stationary
`μ`. Reversibility is not assumed: `𝓔` is the Dirichlet form of the additive reversibilization
`(P + P*)/2`, so `γ` is the spectral gap of `I - (P + P*)/2` on centred functions. That gap is
positive for every irreducible chain, periodic ones included, whereas the absolute gap
`1 - max |λ|` that governs convergence of `Pⁿ` vanishes for a periodic chain. The deterministic
two-cycle has `Pⁿ` oscillating forever and certificate constant `γ = 2`; see the tests.

The bound comes with its own deficit: `‖(I - P) e - γ e‖² ≤ ‖(I - P) e‖² - γ² ‖e‖²` for centred
`e`. So the certificate is attained exactly when the error is an eigenvector of `I - P` with
eigenvalue `γ`. A reversible chain attains it along its gap eigenvector, while the uniform
three-cycle never attains it.

## Main statements

* `FinDist.expect_mul_sub_eq_dirichletForm`: `⟨(I - P) f, f⟩_μ = 𝓔(f)` under stationarity.
* `FinDist.sq_norm_sub_le_of_centeredCoercive`: the certificate with its deficit term.
* `FinDist.expect_poissonDefect`: the stationary mean of the defect is the gain error.
* `FinDist.poisson_error_le`: the certificate for a trial solution of the Poisson equation.
* `FinDist.exists_poisson_of_centeredCoercive`: coercivity on a positive law yields a centred
  solution for every reward, which is unique up to constants, and a unique stationary law.
* `FinDist.centeredCoercive_of_walks`: an explicit constant `2 q / D²` from walks of length at
  most `D` whose edges carry stationary flow at least `q` (a canonical path bound).
* `FinDist.exists_centeredCoercive_of_reach`: every irreducible finite chain is coercive.

## References

The Dirichlet form and the additive reversibilization of a nonreversible chain (Fill, 1991);
canonical path bounds on a spectral gap (Diaconis and Stroock, 1991; Sinclair, 1992); Popoviciu's
inequality on variances.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

@[expose] public section

/-- A function minus its `μ`-mean. -/
noncomputable def centered (μ : FinDist α) (f : α → ℝ) : α → ℝ :=
  fun i ↦ f i - μ.expect f

/-- The defect of a trial potential `w` and gain `g` in the Poisson equation of reward `r`. -/
noncomputable def poissonDefect (P : α → FinDist α) (r w : α → ℝ) (g : ℝ) : α → ℝ :=
  fun i ↦ r i + ((P i).expect w - w i) - g

/-- The Dirichlet form `½ ∑ᵢ μᵢ ∑ⱼ Pᵢⱼ (fⱼ - fᵢ)²` of the chain `P` under `μ`. -/
noncomputable def dirichletForm (μ : FinDist α) (P : α → FinDist α) (f : α → ℝ) : ℝ :=
  μ.expect (fun i ↦ (P i).expect fun j ↦ (f j - f i) ^ 2) / 2

/-- The Dirichlet form dominates `γ` times the `L²(μ)` energy of every `μ`-centred function: a
spectral gap for `I - (P + P*)/2` on centred functions, with no reversibility assumed. -/
def CenteredCoercive (μ : FinDist α) (P : α → FinDist α) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, μ.expect f = 0 → γ * μ.expect (fun i ↦ f i ^ 2) ≤ dirichletForm μ P f

end

variable {μ : FinDist α} {P : α → FinDist α}

public section

private theorem expect_sq_smul_sub (d : FinDist α) (c e : α → ℝ) (t : ℝ) :
    d.expect (fun i ↦ (t * c i - e i) ^ 2) =
      t ^ 2 * d.expect (fun i ↦ c i ^ 2) - 2 * t * d.expect (fun i ↦ c i * e i) +
        d.expect (fun i ↦ e i ^ 2) := by
  simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The squared deviation from a constant, expanded. -/
theorem expect_sq_sub_const (d : FinDist α) (f : α → ℝ) (c : ℝ) :
    d.expect (fun j ↦ (f j - c) ^ 2) =
      d.expect (fun j ↦ f j ^ 2) - 2 * c * d.expect f + c ^ 2 := by
  have h1 : ∑ j, d.pmf j = 1 := d.sum_one
  simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  have : ∑ j, d.pmf j * c ^ 2 = c ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]
  rw [← this, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem expect_lin (d : FinDist α) (a b c : α → ℝ) (x y z : ℝ) :
    d.expect (fun i ↦ x * a i + y * b i + z * c i) =
      x * d.expect a + y * d.expect b + z * d.expect c := by
  simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Dirichlet form is a sum of squares. -/
theorem dirichletForm_nonneg (μ : FinDist α) (P : α → FinDist α) (f : α → ℝ) :
    0 ≤ dirichletForm μ P f :=
  div_nonneg (expect_nonneg _ _ fun _ ↦ expect_nonneg _ _ fun _ ↦ sq_nonneg _) zero_le_two

/-- For a stationary law, the quadratic form of `I - P` is the Dirichlet form. No
reversibility is needed. -/
theorem expect_mul_sub_eq_dirichletForm (hμ : finMixture μ P = μ) (f : α → ℝ) :
    μ.expect (fun i ↦ f i * (f i - (P i).expect f)) = dirichletForm μ P f := by
  have hs : μ.expect (fun i ↦ (P i).expect fun j ↦ f j ^ 2) = μ.expect fun j ↦ f j ^ 2 := by
    rw [← expect_finMixture, hμ]
  have hi : (fun i ↦ (P i).expect fun j ↦ (f j - f i) ^ 2) = fun i ↦
      1 * (P i).expect (fun j ↦ f j ^ 2) + (-2) * (f i * (P i).expect f) + 1 * f i ^ 2 := by
    funext i
    rw [expect_sq_sub_const]
    ring
  have hl : (fun i ↦ f i * (f i - (P i).expect f)) =
      fun i ↦ 1 * f i ^ 2 + (-1) * (f i * (P i).expect f) + 0 * f i ^ 2 := by
    funext i
    ring
  rw [dirichletForm, hi, hl, expect_lin, expect_lin, hs]
  ring

/-! ### The certificate -/

/-- The residual certificate with its deficit. For a stationary law and a `μ`-centred `e`, a
coercivity margin `γ ≥ 0` gives `‖(I - P) e - γ e‖² + γ² ‖e‖² ≤ ‖(I - P) e‖²` in `L²(μ)`. -/
theorem sq_norm_sub_le_of_centeredCoercive (hμ : finMixture μ P = μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hc : CenteredCoercive μ P γ) (e : α → ℝ) (he : μ.expect e = 0) :
    μ.expect (fun i ↦ (e i - (P i).expect e - γ * e i) ^ 2) +
        γ ^ 2 * μ.expect (fun i ↦ e i ^ 2) ≤
      μ.expect fun i ↦ (e i - (P i).expect e) ^ 2 := by
  have hB := hc e he
  rw [← expect_mul_sub_eq_dirichletForm hμ] at hB
  have hq := expect_sq_smul_sub μ e (fun i ↦ e i - (P i).expect e) γ
  have hsym : (fun i ↦ (e i - (P i).expect e - γ * e i) ^ 2) =
      fun i ↦ (γ * e i - (e i - (P i).expect e)) ^ 2 := by
    funext i
    ring
  rw [hsym, hq]
  nlinarith [mul_le_mul_of_nonneg_left hB hγ]

/-- A centred function has mean zero. -/
theorem expect_centered (μ : FinDist α) (f : α → ℝ) : μ.expect (centered μ f) = 0 := by
  change μ.expect (fun i ↦ f i - μ.expect f) = 0
  rw [expect_sub, expect_const, sub_self]

/-- Any law averages a centred function to its average minus the centring mean. -/
theorem expect_centered_row (μ d : FinDist α) (f : α → ℝ) :
    d.expect (centered μ f) = d.expect f - μ.expect f := by
  change d.expect (fun i ↦ f i - μ.expect f) = _
  rw [expect_sub, expect_const]

/-- Centring leaves `(I - P) f` unchanged. -/
theorem centered_sub_expect (μ : FinDist α) (P : α → FinDist α) (f : α → ℝ) (i : α) :
    centered μ f i - (P i).expect (centered μ f) = f i - (P i).expect f := by
  rw [expect_centered_row]
  simp only [centered]
  ring

/-- The certificate for an arbitrary function: coercivity `γ ≥ 0` gives
`γ² ‖f - μ f‖² ≤ ‖(I - P) f‖²` in `L²(μ)`. -/
theorem sq_mul_expect_centered_sq_le (hμ : finMixture μ P = μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hc : CenteredCoercive μ P γ) (f : α → ℝ) :
    γ ^ 2 * μ.expect (fun i ↦ centered μ f i ^ 2) ≤
      μ.expect fun i ↦ (f i - (P i).expect f) ^ 2 := by
  have h := sq_norm_sub_le_of_centeredCoercive hμ hγ hc (centered μ f) (expect_centered μ f)
  simp only [centered_sub_expect] at h
  have h0 : 0 ≤ μ.expect (fun i ↦ (f i - (P i).expect f - γ * centered μ f i) ^ 2) :=
    expect_nonneg _ _ fun _ ↦ sq_nonneg _
  linarith

/-- The `L²(μ)` energy splits into the centred energy and the squared mean. -/
theorem expect_sq_eq_centered_add (μ : FinDist α) (f : α → ℝ) :
    μ.expect (fun i ↦ f i ^ 2) = μ.expect (fun i ↦ centered μ f i ^ 2) + μ.expect f ^ 2 := by
  have h := expect_sq_sub_const μ f (μ.expect f)
  simp only [centered]
  rw [h]
  ring

/-- The stationary mean of the defect of a trial pair `(w, g')` is the gain error
`μ.expect r - g'`, whatever the trial potential. -/
theorem expect_poissonDefect (hμ : finMixture μ P = μ) (r w : α → ℝ) (g' : ℝ) :
    μ.expect (poissonDefect P r w g') = μ.expect r - g' := by
  have hd := expect_drift_eq_zero hμ w
  have hf : poissonDefect P r w g' =
      fun i ↦ 1 * r i + 1 * ((P i).expect w - w i) + (-g') * (fun _ ↦ (1 : ℝ)) i := by
    funext i
    simp only [poissonDefect]
    ring
  rw [hf, expect_lin, hd, expect_const]
  ring

/-- An exact solution of the Poisson equation earns the stationary mean reward. -/
theorem gain_eq_expect_of_poisson (hμ : finMixture μ P = μ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) : g = μ.expect r := by
  have h0 : poissonDefect P r v g = fun _ ↦ 0 := funext fun i ↦ by
    simp only [poissonDefect, hv, sub_self]
  have h := expect_poissonDefect hμ r v g
  rw [h0, expect_const] at h
  linarith

/-- **The Poisson residual certificate.** Let `v` solve the Poisson equation with gain `g`. For
any trial pair `(w, g')`, the gain error is the mean defect, and coercivity `γ ≥ 0` bounds the
centred potential error by the centred defect:
`γ² ‖(w - v) - μ (w - v)‖² ≤ ‖ρ - μ ρ‖²` in `L²(μ)`. No mixing or reversibility is assumed. -/
theorem poisson_error_le (hμ : finMixture μ P = μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hc : CenteredCoercive μ P γ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) (w : α → ℝ) (g' : ℝ) :
    g - g' = μ.expect (poissonDefect P r w g') ∧
      γ ^ 2 * μ.expect (fun i ↦ centered μ (fun j ↦ w j - v j) i ^ 2) ≤
        μ.expect fun i ↦ centered μ (poissonDefect P r w g') i ^ 2 := by
  have hg := gain_eq_expect_of_poisson hμ hv
  have hm := expect_poissonDefect hμ r w g'
  refine ⟨by rw [hm, hg], ?_⟩
  have h := sq_mul_expect_centered_sq_le hμ hγ hc (fun j ↦ w j - v j)
  have he : (fun i ↦ ((fun j ↦ w j - v j) i - (P i).expect (fun j ↦ w j - v j)) ^ 2) =
      fun i ↦ centered μ (poissonDefect P r w g') i ^ 2 := by
    funext i
    rw [expect_sub]
    simp only [centered, hm, poissonDefect]
    rw [← hg, ← neg_sq]
    congr 1
    linarith [hv i]
  rwa [he] at h

/-- With a deficit-free certificate the error is an eigenvector: if the certificate holds with
equality for a centred `e`, then `(I - P) e = γ e` on the support of `μ`. -/
theorem sub_expect_eq_smul_of_certificate_eq (hμ : finMixture μ P = μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hc : CenteredCoercive μ P γ) {e : α → ℝ} (he : μ.expect e = 0)
    (heq : μ.expect (fun i ↦ (e i - (P i).expect e) ^ 2) = γ ^ 2 * μ.expect fun i ↦ e i ^ 2)
    {i : α} (hi : 0 < μ.pmf i) : e i - (P i).expect e = γ * e i := by
  have h := sq_norm_sub_le_of_centeredCoercive hμ hγ hc e he
  have hz : μ.expect (fun i ↦ (e i - (P i).expect e - γ * e i) ^ 2) = 0 :=
    le_antisymm (by linarith) (expect_nonneg _ _ fun _ ↦ sq_nonneg _)
  rw [expect_eq_sum] at hz
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    smul_nonneg (μ.nonneg j) (sq_nonneg (e j - (P j).expect e - γ * e j))).mp hz i
    (Finset.mem_univ i)
  rw [smul_eq_mul] at hzi
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp hzi).resolve_left hi.ne')
  linarith

/-! ### Existence and uniqueness -/

private theorem eq_zero_of_expect_sq_le_zero {f : α → ℝ} (hpos : ∀ i, 0 < μ.pmf i)
    (h : μ.expect (fun i ↦ f i ^ 2) ≤ 0) (i : α) : f i = 0 := by
  have hz : μ.expect (fun i ↦ f i ^ 2) = 0 :=
    le_antisymm h (expect_nonneg _ _ fun _ ↦ sq_nonneg _)
  rw [expect_eq_sum] at hz
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    smul_nonneg (μ.nonneg j) (sq_nonneg (f j))).mp hz i (Finset.mem_univ i)
  rw [smul_eq_mul] at hzi
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp hzi).resolve_left (hpos i).ne')

/-- Coercivity on a positive stationary law solves every Poisson equation: each reward has a
`μ`-centred potential with gain `μ.expect r`. The solution comes from inverting `I - P` on
centred functions, where coercivity makes it injective. -/
theorem exists_poisson_of_centeredCoercive (hμ : finMixture μ P = μ) (hpos : ∀ i, 0 < μ.pmf i)
    {γ : ℝ} (hγ : 0 < γ) (hc : CenteredCoercive μ P γ) (r : α → ℝ) :
    ∃ v : α → ℝ, μ.expect v = 0 ∧ ∀ i, r i + ((P i).expect v - v i) = μ.expect r := by
  let T : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun v i ↦ (P i).expect v
      map_add' := fun v w ↦ funext fun i ↦ (P i).expect_add v w
      map_smul' := fun c v ↦ funext fun i ↦ (P i).expect_smul c v }
  let φ : (α → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := μ.expect
      map_add' := μ.expect_add
      map_smul' := μ.expect_smul }
  let L : (α → ℝ) →ₗ[ℝ] (α → ℝ) := LinearMap.id - T
  have hL (v : α → ℝ) (i : α) : L v i = v i - (P i).expect v := rfl
  have hmap : ∀ v ∈ LinearMap.ker φ, L v ∈ LinearMap.ker φ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change μ.expect (fun i ↦ v i - (P i).expect v) = 0
    rw [expect_sub, ← expect_finMixture, hμ, sub_self]
  let L₀ := L.restrict hmap
  have hinj : Function.Injective L₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' (i : α) : x.1 i - (P i).expect x.1 = 0 := by
      have := congrArg (fun y : LinearMap.ker φ ↦ y.1 i) hx
      simpa [L₀, LinearMap.restrict_apply, hL] using this
    have hcx := hc x.1 (LinearMap.mem_ker.mp x.2)
    rw [← expect_mul_sub_eq_dirichletForm hμ] at hcx
    simp only [hx', mul_zero, expect_const] at hcx
    have hle : μ.expect (fun i ↦ x.1 i ^ 2) ≤ 0 := by
      by_contra hne
      push Not at hne
      linarith [mul_pos hγ hne]
    exact Subtype.ext (funext fun i ↦ eq_zero_of_expect_sq_le_zero hpos hle i)
  have hsurj : Function.Surjective L₀ := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj ⟨centered μ r, LinearMap.mem_ker.mpr (expect_centered μ r)⟩
  refine ⟨x.1, LinearMap.mem_ker.mp x.2, fun i ↦ ?_⟩
  have := congrArg (fun y : LinearMap.ker φ ↦ y.1 i) hx
  simp only [L₀, LinearMap.restrict_apply, hL, centered] at this
  linarith

/-- Under coercivity on a positive stationary law, Poisson solutions share their gain and differ
by a constant. -/
theorem poisson_unique_of_centeredCoercive (hμ : finMixture μ P = μ) (hpos : ∀ i, 0 < μ.pmf i)
    {γ : ℝ} (hγ : 0 < γ) (hc : CenteredCoercive μ P γ) {r v w : α → ℝ} {g g' : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) (hw : ∀ i, r i + ((P i).expect w - w i) = g') :
    g = g' ∧ ∀ i, w i = v i + μ.expect (fun j ↦ w j - v j) := by
  have hg := gain_eq_expect_of_poisson hμ hv
  have hg' := gain_eq_expect_of_poisson hμ hw
  refine ⟨hg.trans hg'.symm, fun i ↦ ?_⟩
  obtain ⟨-, h⟩ := poisson_error_le hμ hγ.le hc hv w g'
  have h0 : poissonDefect P r w g' = fun _ ↦ 0 := funext fun j ↦ by
    simp only [poissonDefect, hw, sub_self]
  have hc0 : (fun j ↦ centered μ (poissonDefect P r w g') j ^ 2) = fun _ ↦ 0 := by
    funext j
    simp only [centered, h0, expect_const, sub_self]
    norm_num
  rw [hc0, expect_const] at h
  have hle : μ.expect (fun j ↦ centered μ (fun k ↦ w k - v k) j ^ 2) ≤ 0 := by
    by_contra hne
    push Not at hne
    nlinarith [mul_pos (pow_pos hγ 2) hne]
  have := eq_zero_of_expect_sq_le_zero hpos hle i
  simp only [centered] at this
  linarith

/-- Coercivity on a positive stationary law leaves no room for a second stationary law. -/
theorem stationary_unique_of_centeredCoercive (hμ : finMixture μ P = μ)
    (hpos : ∀ i, 0 < μ.pmf i) {γ : ℝ} (hγ : 0 < γ) (hc : CenteredCoercive μ P γ)
    {ν : FinDist α} (hν : finMixture ν P = ν) : ν = μ := by
  classical
  apply FinDist.ext
  intro j
  let r : α → ℝ := fun i ↦ if i = j then 1 else 0
  obtain ⟨v, -, hv⟩ := exists_poisson_of_centeredCoercive hμ hpos hγ hc r
  have h := (exists_poisson_iff P r (μ.expect r)).mp ⟨v, hv⟩ ν hν
  have he (d : FinDist α) : d.expect r = d.pmf j := by
    simp [r, expect_eq_sum]
  rwa [he, he] at h

/-! ### An explicit margin from walks -/

private theorem walk_nonneg {x y : α} {s : ℝ} (h : SupportWalk P (fun _ ↦ (1 : ℝ)) x y s) :
    0 ≤ s := by
  induction h with
  | refl => exact le_rfl
  | tail _ _ ih => linarith

private theorem abs_sub_le_of_walk (f : α → ℝ) {b : ℝ}
    (hb : ∀ u w, 0 < (P u).pmf w → |f w - f u| ≤ b) {x y : α} {s : ℝ}
    (h : SupportWalk P (fun _ ↦ (1 : ℝ)) x y s) : |f y - f x| ≤ s * b := by
  induction h with
  | refl => simp
  | @tail j k t _ hjk ih =>
    calc |f k - f x| ≤ |f j - f x| + |f k - f j| := by
          rw [show f k - f x = (f j - f x) + (f k - f j) by ring]
          exact abs_add_le _ _
      _ ≤ t * b + b := add_le_add ih (hb j k hjk)
      _ = (t + 1) * b := by ring

private theorem edge_sq_le (f : α → ℝ) {q : ℝ}
    (hq : ∀ u w, 0 < (P u).pmf w → q ≤ μ.pmf u * (P u).pmf w) {u w : α}
    (huw : 0 < (P u).pmf w) : q * (f w - f u) ^ 2 ≤ 2 * dirichletForm μ P f := by
  have h2 : 2 * dirichletForm μ P f = ∑ i, μ.pmf i * ∑ j, (P i).pmf j * (f j - f i) ^ 2 := by
    simp only [dirichletForm, expect_eq_sum, smul_eq_mul]
    ring
  rw [h2]
  calc q * (f w - f u) ^ 2 ≤ μ.pmf u * ((P u).pmf w * (f w - f u) ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hq u w huw) (sq_nonneg _)
    _ ≤ μ.pmf u * ∑ j, (P u).pmf j * (f j - f u) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg u)
        exact Finset.single_le_sum (f := fun j ↦ (P u).pmf j * (f j - f u) ^ 2)
          (fun j _ ↦ mul_nonneg ((P u).nonneg j) (sq_nonneg _)) (Finset.mem_univ w)
    _ ≤ ∑ i, μ.pmf i * ∑ j, (P i).pmf j * (f j - f i) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ μ.pmf i * ∑ j, (P i).pmf j * (f j - f i) ^ 2)
          (fun i _ ↦ mul_nonneg (μ.nonneg i) (Finset.sum_nonneg fun j _ ↦
            mul_nonneg ((P i).nonneg j) (sq_nonneg _))) (Finset.mem_univ u)

/-- Popoviciu's inequality for a centred function: `‖f‖² ≤ (max f - min f)² / 4`. -/
private theorem expect_sq_le_of_bounds (d : FinDist α) {f : α → ℝ} (hf : d.expect f = 0)
    {m M : ℝ} (hm : ∀ i, m ≤ f i) (hM : ∀ i, f i ≤ M) :
    d.expect (fun i ↦ f i ^ 2) ≤ (M - m) ^ 2 / 4 := by
  have hnn : 0 ≤ d.expect (fun i ↦ (-1) * f i ^ 2 + (m + M) * f i + (-(m * M)) *
      (fun _ ↦ (1 : ℝ)) i) :=
    expect_nonneg _ _ fun i ↦ by nlinarith [hm i, hM i]
  rw [expect_lin, hf, expect_const] at hnn
  nlinarith [sq_nonneg (M + m)]

/-- **A canonical path margin.** Suppose every ordered pair of states is joined by a walk of at
most `D` positive-probability transitions, and every such transition carries stationary flow
`μᵢ Pᵢⱼ ≥ q > 0`. Then the centred Dirichlet form is coercive with margin `2 q / D²`. Periodic
chains are allowed, and the margin needs no stationarity: it compares the Dirichlet form with the
`μ`-variance for any law `μ`. -/
theorem centeredCoercive_of_walks {q D : ℝ} (hq0 : 0 < q)
    (hq : ∀ u w, 0 < (P u).pmf w → q ≤ μ.pmf u * (P u).pmf w)
    (hD : ∀ x y, ∃ s ≤ D, SupportWalk P (fun _ ↦ (1 : ℝ)) x y s) :
    CenteredCoercive μ P (2 * q / D ^ 2) := by
  intro f hf
  obtain ⟨i₀, -⟩ := μ.exists_pmf_pos
  have : Nonempty α := ⟨i₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_min f
  obtain ⟨b, hb⟩ := Finite.exists_max f
  set E := dirichletForm μ P f
  have hE := dirichletForm_nonneg μ P f
  set B := Real.sqrt (2 * E / q)
  have hstep : ∀ u w, 0 < (P u).pmf w → |f w - f u| ≤ B := by
    intro u w huw
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hq0]
    linarith [edge_sq_le f hq huw]
  obtain ⟨s, hsD, hw⟩ := hD a b
  have hs0 := walk_nonneg hw
  have hab := abs_sub_le_of_walk f hstep hw
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hosc : f b - f a ≤ D * B :=
    (le_abs_self _).trans (hab.trans (mul_le_mul_of_nonneg_right hsD hB0))
  have hosc0 : 0 ≤ f b - f a := by linarith [ha b]
  have hBsq : B ^ 2 = 2 * E / q := Real.sq_sqrt (div_nonneg (by linarith) hq0.le)
  have hvar := expect_sq_le_of_bounds μ hf ha hb
  have hsq : (f b - f a) ^ 2 ≤ D ^ 2 * (2 * E / q) := by
    rw [← hBsq, ← mul_pow]
    exact pow_le_pow_left₀ hosc0 hosc 2
  rcases (sq_nonneg D).eq_or_lt with hD0 | hDpos
  · rw [← hD0, div_zero, zero_mul]
    exact hE
  · have hA : μ.expect (fun i ↦ f i ^ 2) ≤ D ^ 2 * (2 * E / q) / 4 := by linarith
    calc 2 * q / D ^ 2 * μ.expect (fun i ↦ f i ^ 2)
        ≤ 2 * q / D ^ 2 * (D ^ 2 * (2 * E / q) / 4) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = E := by
          have : D ≠ 0 := fun h ↦ by simp [h] at hDpos
          field_simp
          ring

private theorem walk_of_reach {x y : α}
    (h : Relation.ReflTransGen (fun a b ↦ 0 < (P a).pmf b) x y) :
    ∃ s, SupportWalk P (fun _ ↦ (1 : ℝ)) x y s := by
  induction h with
  | refl => exact ⟨0, SupportWalk.refl⟩
  | tail _ hbc ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, SupportWalk.tail hs hbc⟩

private theorem pos_of_reach (hμ : finMixture μ P = μ) {x y : α} (hx : 0 < μ.pmf x)
    (h : Relation.ReflTransGen (fun a b ↦ 0 < (P a).pmf b) x y) : 0 < μ.pmf y := by
  induction h with
  | refl => exact hx
  | @tail b c _ hbc ih =>
    rw [← hμ, finMixture_pmf]
    exact lt_of_lt_of_le (mul_pos ih hbc) (Finset.single_le_sum
      (f := fun i ↦ μ.pmf i * (P i).pmf c)
      (fun i _ ↦ mul_nonneg (μ.nonneg i) ((P i).nonneg c)) (Finset.mem_univ b))

/-- A stationary law of an irreducible finite chain charges every state. -/
theorem pmf_pos_of_reach (hμ : finMixture μ P = μ)
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < (P a).pmf b) x y) (y : α) :
    0 < μ.pmf y := by
  obtain ⟨x, hx⟩ := μ.exists_pmf_pos
  exact pos_of_reach hμ hx (hirr x y)

/-- **Every irreducible finite chain is coercive.** For any stationary law of an irreducible
finite chain, periodic or not, the centred Dirichlet form has a positive margin, with an explicit
canonical path constant. Hence the Poisson residual certificate always applies. -/
theorem exists_centeredCoercive_of_reach (hμ : finMixture μ P = μ)
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < (P a).pmf b) x y) :
    ∃ γ > 0, CenteredCoercive μ P γ := by
  classical
  have hpos := pmf_pos_of_reach hμ hirr
  obtain ⟨i₀, -⟩ := μ.exists_pmf_pos
  let S := (Finset.univ : Finset (α × α)).filter fun p ↦ 0 < (P p.1).pmf p.2
  obtain ⟨j₀, hj₀⟩ := (P i₀).exists_pmf_pos
  have hS : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let q := S.inf' hS fun p ↦ μ.pmf p.1 * (P p.1).pmf p.2
  have hq0 : 0 < q := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact mul_pos (hpos p.1) (Finset.mem_filter.mp hp).2
  have hq : ∀ u w, 0 < (P u).pmf w → q ≤ μ.pmf u * (P u).pmf w := fun u w huw ↦
    Finset.inf'_le (f := fun p : α × α ↦ μ.pmf p.1 * (P p.1).pmf p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, w), huw⟩)
  choose len hlen using fun x y ↦ walk_of_reach (hirr x y)
  let D := ∑ p : α × α, len p.1 p.2 + 1
  have hsum : 0 ≤ ∑ p : α × α, len p.1 p.2 :=
    Finset.sum_nonneg fun p _ ↦ walk_nonneg (hlen p.1 p.2)
  have hD : ∀ x y, ∃ s ≤ D, SupportWalk P (fun _ ↦ (1 : ℝ)) x y s := fun x y ↦
    ⟨len x y, (Finset.single_le_sum (f := fun p : α × α ↦ len p.1 p.2)
      (fun p _ ↦ walk_nonneg (hlen p.1 p.2)) (Finset.mem_univ (x, y))).trans
        (le_add_of_nonneg_right zero_le_one), hlen x y⟩
  have hD0 : 0 < D := by positivity
  exact ⟨2 * q / D ^ 2, by positivity, centeredCoercive_of_walks hq0 hq hD⟩

end

end MathEconLib.Probability.FinDist
