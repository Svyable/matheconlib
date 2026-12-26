/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.CertifiedVariance
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tests for the Poisson residual certificate

* **Sharpness.** A two-state chain that switches with probability `a` has certificate margin
  exactly `2a`, and every error attains the certificate: `(2a)² ‖e - μ e‖² = ‖(I - P) e‖²`.
  So `1/γ` cannot be improved.
* **Falsifier for a mixing route.** At `a = 1` the chain alternates deterministically. The
  iterates `Pⁿ f` of the sign reward oscillate forever and the Neumann series `∑ Pⁿ f` has no
  sum, yet the certificate holds exactly with margin `2` and the canonical path bound already
  certifies margin `1`.
* **Strictness without reversibility.** The uniform three-cycle has margin exactly `3/2`, while
  `‖(I - P) e‖² = 3 ‖e‖²` for every centred `e`, so no nonzero error attains the certificate.
-/

open MathEconLib.Probability FinDist Filter Topology

namespace PoissonCertificateTest

@[expose] public noncomputable section

/-! ### The two-state switch -/

/-- Switch state with probability `a`, stay otherwise. -/
def switch (a : unitInterval) : Bool → FinDist Bool :=
  fun i ↦ FinDist.mixture a (FinDist.pure (!i)) (FinDist.pure i)

theorem switch_expect (a : unitInterval) (i : Bool) (f : Bool → ℝ) :
    (switch a i).expect f = a * f (!i) + (1 - a) * f i := by
  simp only [switch, expect_mixture, expect_pure, smul_eq_mul]

theorem switch_stationary (a : unitInterval) :
    finMixture FinDist.uniform (switch a) = FinDist.uniform := by
  apply FinDist.ext
  intro j
  rw [finMixture_pmf]
  cases j <;> simp only [Fintype.sum_bool, switch, mixture_pmf, pure_pmf, uniform_pmf,
    Fintype.card_bool] <;> simp <;> ring

theorem uniform_bool_expect (f : Bool → ℝ) :
    (FinDist.uniform : FinDist Bool).expect f = (f true + f false) / 2 := by
  simp only [expect_eq_sum, uniform_pmf, Fintype.card_bool, Fintype.sum_bool, smul_eq_mul]
  ring

/-- The switch's Dirichlet form is `a/2` times the squared jump. -/
theorem switch_dirichletForm (a : unitInterval) (f : Bool → ℝ) :
    dirichletForm FinDist.uniform (switch a) f = a / 2 * (f true - f false) ^ 2 := by
  simp only [dirichletForm, uniform_bool_expect, switch_expect, Bool.not_true, Bool.not_false]
  ring

/-- The switch is coercive with margin `2a` ... -/
theorem switch_coercive (a : unitInterval) :
    CenteredCoercive FinDist.uniform (switch a) (2 * a) := by
  intro f hf
  rw [uniform_bool_expect] at hf
  rw [switch_dirichletForm, uniform_bool_expect]
  have : f false = -f true := by linarith
  rw [this]
  nlinarith [a.2.1]

/-- ... and with no larger margin: `2a` is the exact gap of `I - P` on centred functions. -/
theorem switch_not_coercive (a : unitInterval) {γ : ℝ} (hγ : 2 * a < γ) :
    ¬ CenteredCoercive FinDist.uniform (switch a) γ := by
  intro h
  have := h (fun i ↦ if i then 1 else -1) (by rw [uniform_bool_expect]; norm_num)
  rw [switch_dirichletForm, uniform_bool_expect] at this
  norm_num at this
  linarith

/-- **Sharpness.** Every error attains the certificate: `(2a)² ‖e - μ e‖² = ‖(I - P) e‖²`. -/
theorem switch_certificate_eq (a : unitInterval) (e : Bool → ℝ) :
    (2 * a) ^ 2 * FinDist.uniform.expect (fun i ↦ centered FinDist.uniform e i ^ 2) =
      FinDist.uniform.expect fun i ↦ (e i - (switch a i).expect e) ^ 2 := by
  simp only [centered, uniform_bool_expect, switch_expect, Bool.not_true, Bool.not_false]
  ring

/-! ### The deterministic two-cycle: no mixing, exact certificate -/

/-- The alternating chain. -/
def flip : Bool → FinDist Bool := fun i ↦ FinDist.pure (!i)

theorem switch_one : switch 1 = flip := by
  funext i
  apply FinDist.ext
  intro j
  simp [switch, flip]

/-- The sign reward. -/
def sgn : Bool → ℝ := fun i ↦ if i then 1 else -1

/-- One step of the chain acting on rewards. -/
def step (f : Bool → ℝ) : Bool → ℝ := fun i ↦ (flip i).expect f

theorem step_sgn : step sgn = fun i ↦ -sgn i := by
  funext i
  cases i <;> simp [step, flip, sgn, expect_pure]

/-- The absolute gap is zero: the sign is an eigenvector of `P` with eigenvalue `-1`. -/
theorem iterate_step_sgn (n : ℕ) : step^[n] sgn true = (-1) ^ n := by
  have h : ∀ n, step^[n] sgn = fun i ↦ (-1) ^ n * sgn i := by
    intro n
    induction n with
    | zero => funext i; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      cases i <;> simp [step, flip, sgn, expect_pure, pow_succ]
  simp [h, sgn]

private theorem not_tendsto_of_alternating {u : ℕ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (he : ∀ n, u (2 * n) = x) (ho : ∀ n, u (2 * n + 1) = y) :
    ¬ ∃ L, Tendsto u atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [id]; omega) tendsto_id
  have h3 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ _) h2
  have hx : Tendsto (fun n ↦ u (2 * n)) atTop (𝓝 L) := hL.comp h2
  have hy : Tendsto (fun n ↦ u (2 * n + 1)) atTop (𝓝 L) := hL.comp h3
  simp only [he, ho] at hx hy
  exact hxy ((tendsto_const_nhds_iff.mp hx).trans (tendsto_const_nhds_iff.mp hy).symm)

/-- **Falsifier, part one.** The iterates `Pⁿ sgn` never converge, so no mixing time or
convergence rate of `Pⁿ` is available. -/
theorem flip_iterates_diverge : ¬ ∃ L, Tendsto (fun n ↦ step^[n] sgn true) atTop (𝓝 L) :=
  not_tendsto_of_alternating (x := 1) (y := -1) (by norm_num)
    (fun n ↦ by rw [iterate_step_sgn, pow_mul]; norm_num)
    (fun n ↦ by rw [iterate_step_sgn, pow_succ, pow_mul]; norm_num)

theorem neumann_partial_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, step^[k] sgn true = (1 - (-1) ^ n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, iterate_step_sgn, pow_succ]
    ring

/-- **Falsifier, part two.** The Neumann series `∑ₖ Pᵏ sgn`, the usual mixing-route formula for
the Poisson potential, has no sum: its partial sums alternate between `0` and `1`. -/
theorem flip_neumann_diverges :
    ¬ ∃ L, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, step^[k] sgn true) atTop (𝓝 L) :=
  not_tendsto_of_alternating (x := 0) (y := 1) (by norm_num)
    (fun n ↦ by rw [neumann_partial_sum, pow_mul]; norm_num)
    (fun n ↦ by rw [neumann_partial_sum, pow_succ, pow_mul]; norm_num)

/-- Yet half the sign is an exact potential with gain `0` ... -/
theorem flip_poisson : ∀ i, sgn i + ((flip i).expect (fun j ↦ sgn j / 2) - sgn i / 2) = 0 := by
  intro i
  cases i <;> norm_num [flip, sgn, expect_pure]

/-- ... the certificate margin is exactly `2` ... -/
theorem flip_coercive : CenteredCoercive FinDist.uniform flip 2 := by
  have h := switch_coercive 1
  rwa [switch_one, Set.Icc.coe_one, mul_one] at h

/-- ... and the canonical path bound, with flow `q = 1/2` on each edge and walks of length one,
already certifies margin `1` on this periodic chain. -/
theorem flip_coercive_of_walks : CenteredCoercive FinDist.uniform flip 1 := by
  have h := centeredCoercive_of_walks (μ := FinDist.uniform) (P := flip) (q := 1 / 2) (D := 1)
    (by norm_num)
    (fun u w huw ↦ by
      cases u <;> cases w <;> simp_all [flip])
    (fun x y ↦ by
      by_cases hxy : x = y
      · exact ⟨0, by norm_num, hxy ▸ SupportWalk.refl⟩
      · refine ⟨0 + 1, by norm_num, SupportWalk.tail SupportWalk.refl ?_⟩
        cases x <;> cases y <;> simp_all [flip])
  norm_num at h
  exact h

/-- **The certificate on the periodic chain.** For every trial potential `w` and gain `g'` of
the sign reward, the gain error is the mean defect and `4 ‖(w - sgn/2) - μ(w - sgn/2)‖²` is at
most the centred defect energy. -/
theorem flip_certificate (w : Bool → ℝ) (g' : ℝ) :
    0 - g' = FinDist.uniform.expect (poissonDefect flip sgn w g') ∧
      2 ^ 2 * FinDist.uniform.expect
          (fun i ↦ centered FinDist.uniform (fun j ↦ w j - sgn j / 2) i ^ 2) ≤
        FinDist.uniform.expect fun i ↦ centered FinDist.uniform (poissonDefect flip sgn w g') i ^ 2 :=
  poisson_error_le (switch_one ▸ switch_stationary 1) (by norm_num) flip_coercive flip_poisson
    w g'

/-! ### The uniform three-cycle: the certificate is strict without reversibility -/

/-- Rotate the three states. -/
def cyc : Fin 3 → FinDist (Fin 3) := fun i ↦ FinDist.pure (i + 1)

theorem uniform_three_expect (f : Fin 3 → ℝ) :
    (FinDist.uniform : FinDist (Fin 3)).expect f = (f 0 + f 1 + f 2) / 3 := by
  simp only [expect_eq_sum, uniform_pmf, Fintype.card_fin, Fin.sum_univ_three, smul_eq_mul]
  ring

theorem cyc_stationary : finMixture FinDist.uniform cyc = FinDist.uniform := by
  apply FinDist.ext
  intro j
  rw [finMixture_pmf]
  fin_cases j <;> simp [cyc, Fin.sum_univ_three]

theorem cyc_expect (i : Fin 3) (f : Fin 3 → ℝ) : (cyc i).expect f = f (i + 1) := expect_pure _ _

/-- The uniform three-cycle has margin `3/2` ... -/
theorem cyc_coercive : CenteredCoercive FinDist.uniform cyc (3 / 2) := by
  intro f hf
  rw [uniform_three_expect] at hf
  simp only [dirichletForm, uniform_three_expect, cyc_expect]
  norm_num
  nlinarith [sq_nonneg (f 0 + f 1 + f 2)]

/-- ... exactly: no larger margin holds. -/
theorem cyc_not_coercive {γ : ℝ} (hγ : 3 / 2 < γ) :
    ¬ CenteredCoercive FinDist.uniform cyc γ := by
  intro h
  have := h ![1, -1, 0] (by rw [uniform_three_expect]; simp)
  simp only [dirichletForm, uniform_three_expect, cyc_expect] at this
  norm_num at this
  linarith

/-- On centred functions `‖(I - P) e‖² = 3 ‖e‖²`, which exceeds `γ² ‖e‖² = (9/4) ‖e‖²`: the
error of any wrong trial potential stays strictly inside the certificate. -/
theorem cyc_certificate_strict (e : Fin 3 → ℝ) (he : FinDist.uniform.expect e = 0)
    (hne : e ≠ 0) :
    (3 / 2) ^ 2 * FinDist.uniform.expect (fun i ↦ e i ^ 2) <
      FinDist.uniform.expect fun i ↦ (e i - (cyc i).expect e) ^ 2 := by
  rw [uniform_three_expect] at he
  simp only [uniform_three_expect, cyc_expect]
  have hne' : e 0 ≠ 0 ∨ e 1 ≠ 0 ∨ e 2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext fun i ↦ by fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2])
  have hpos : 0 < e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 := by
    rcases hne' with h | h | h <;> positivity
  norm_num
  nlinarith [sq_nonneg (e 0 + e 1 + e 2)]

/-! ### Certified long-run variance on the switch -/

/-- For `a > 0`, the sign reward has potential `sgn / (2a)` with gain `0` under the switch. -/
theorem switch_poisson (a : unitInterval) (ha : 0 < (a : ℝ)) :
    ∀ i, sgn i + ((switch a i).expect (fun j ↦ sgn j / (2 * a)) - sgn i / (2 * a)) = 0 := by
  intro i
  rw [switch_expect]
  cases i <;> simp [sgn] <;> field_simp <;> ring

/-- Any trial potential for the sign reward estimates its long-run standard deviation within
the centred defect over `2a`, periodic case `a = 1` included. -/
example (a : unitInterval) (ha : 0 < (a : ℝ)) (w : Bool → ℝ) (g' : ℝ) :
    |√(longRunVariance FinDist.uniform (switch a) w) -
        √(longRunVariance FinDist.uniform (switch a) fun j ↦ sgn j / (2 * a))| ≤
      √(FinDist.uniform.expect fun i ↦
          centered FinDist.uniform (poissonDefect (switch a) sgn w g') i ^ 2) / (2 * a) :=
  abs_sqrt_longRunVariance_sub_le (switch_stationary a) (by positivity) (switch_coercive a)
    (switch_poisson a ha) w g'

end

end PoissonCertificateTest

#print axioms FinDist.poisson_error_le
#print axioms FinDist.exists_centeredCoercive_of_reach
#print axioms FinDist.abs_sqrt_longRunVariance_sub_le_of_walks
