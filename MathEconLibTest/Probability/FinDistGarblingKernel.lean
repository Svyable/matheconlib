/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of the garbling-kernel bridge: positive, falsifier, and
boundary controls. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret
  MathEconLib.Probability.GarblingKernel

namespace MathEconLibTest.FinDistGarblingKernel

/-- Positive control: data processing, and the identity kernel attains equality
on opposite point masses. -/
theorem identity_attains_contraction_bound :
    tv (garble FinDist.pure (FinDist.pure true))
        (garble FinDist.pure (FinDist.pure false)) = 1 := by
  rw [garble_pure, garble_pure]
  exact logRegret_pure_true_pure_false.2

/-- Positive control: a fine-law regret certificate transfers through any kernel
to every coarse `[0, 1]` payoff. -/
theorem certificate_transfers {c Δ : ℝ} (hc : 0 < c)
    (K : Bool → FinDist Bool) (μ ν : FinDist Bool)
    (h : c * (tv μ ν) ^ 2 ≤ Δ) (u : Bool → ℝ)
    (hu₀ : ∀ z, 0 ≤ u z) (hu₁ : ∀ z, u z ≤ 1) :
    |(∑ z, (garble K μ).pmf z * u z) - ∑ z, (garble K ν).pmf z * u z|
      ≤ Real.sqrt (Δ / c) :=
  abs_expect_garble_sub_le_sqrt_of_regret hc K μ ν h u hu₀ hu₁

/-- Positive control: garbling order is reflexive and transitive, and the
uninformative experiment is a garbling of every experiment. -/
theorem garbling_order_controls (P Q : Bool → FinDist Bool)
    (h : IsGarblingOf Q P) :
    IsGarblingOf P P ∧ IsGarblingOf Q P
      ∧ IsGarblingOf (fun _ => FinDist.pure true) P :=
  ⟨isGarblingOf_refl P, h.trans (isGarblingOf_refl Q),
    isGarblingOf_const (FinDist.pure true) P⟩

/-- Falsifier control: Brier regret does not contract under garbling, so the
certificate cannot travel through the coarse Brier regret. -/
theorem brier_regret_can_increase :
    ∃ (K : Fin 3 → FinDist Bool) (μ ν : FinDist (Fin 3)),
      brierRegret μ ν < brierRegret (garble K μ) (garble K ν) :=
  brierRegret_not_contracts

/-- Falsifier control: state-independence of the kernel is essential; no kernel
manufactures a perfectly informative experiment from an uninformative one. -/
theorem kernel_cannot_create_information :
    ¬ IsGarblingOf (fun θ : Bool => FinDist.pure θ)
        (fun _ : Bool => FinDist.pure ()) :=
  not_isGarblingOf_state_dependent

/-- Boundary control: a constant kernel collapses opposite point masses from
`TV = 1` to `TV = 0`, so contraction is strict in general. -/
theorem constant_kernel_collapses :
    tv (FinDist.pure true) (FinDist.pure false) = 1
      ∧ ∀ ν : FinDist Bool,
        tv (garble (fun _ => ν) (FinDist.pure true))
          (garble (fun _ => ν) (FinDist.pure false)) = 0 :=
  tv_garble_const_collapse

/-- Boundary control: garbling twice through constant kernels, and the pullback
of a `[0, 1]` payoff, stay in range. -/
theorem pullback_stays_in_range (K : Bool → FinDist Bool)
    (f : Bool × Bool → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    (x : Bool × Bool) :
    0 ≤ ∑ z, (K x.2).pmf z * f (x.1, z)
      ∧ ∑ z, (K x.2).pmf z * f (x.1, z) ≤ 1 :=
  pullback_mem_Icc K f hf₀ hf₁ x

/-- Positive control: per-state score-regret certificates compose at a prior
with the prior-weighted budget, for joint TV, every `[0, 1]` state-and-signal
payoff, and after garbling both experiments through one kernel. -/
theorem prior_joint_certificate_composes {c : ℝ} (hc : 0 < c)
    (π : FinDist Bool) (P Q : Bool → FinDist Bool) (K : Bool → FinDist Bool)
    (Δ : Bool → ℝ) (h : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ Δ θ)
    (f : Bool × Bool → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    tv (joint π P) (joint π Q) ≤ Real.sqrt ((∑ θ, π θ * Δ θ) / c)
      ∧ |(∑ x, (joint π P) x * f x) - ∑ x, (joint π Q) x * f x|
          ≤ Real.sqrt ((∑ θ, π θ * Δ θ) / c)
      ∧ tv (joint π (fun θ => garble K (P θ)))
            (joint π (fun θ => garble K (Q θ)))
          ≤ Real.sqrt ((∑ θ, π θ * Δ θ) / c) :=
  ⟨tv_joint_le_sqrt_of_regret hc π P Q Δ h,
    abs_expect_joint_sub_le_sqrt_of_regret hc π P Q Δ h f hf₀ hf₁,
    tv_joint_garbling_le_sqrt_of_regret hc π P Q K Δ h⟩

/-- Sharpness control: for state-independent experiments the joint TV equals
the common per-state TV at every prior, so the prior-weighted budget cannot be
improved in general (Jensen is attained when per-state TVs agree on the
prior's support). -/
theorem joint_tv_constant_experiment (π : FinDist Bool)
    (μ ν : FinDist Bool) :
    tv (joint π (fun _ => μ)) (joint π (fun _ => ν)) = tv μ ν := by
  rw [tv_joint_eq_sum, ← Finset.sum_mul]
  have hπ1 : (∑ θ, π θ) = 1 := π.sum_one
  rw [hπ1, one_mul]

/-- Falsifier control: a certificate at a single state does not bound joint
TV; the prior-weighted budget needs every state in the prior's support. -/
theorem single_state_certificate_insufficient :
    ∃ (π : FinDist Bool) (P Q : Bool → FinDist Bool),
      (∀ c : ℝ, c * (tv (P true) (Q true)) ^ 2 ≤ 0)
        ∧ tv (joint π P) (joint π Q) = 1 :=
  tv_joint_single_state_certificate_insufficient

/-- Boundary control: zero per-state regret at a positive constant forces
exact joint recovery, and a uniform budget works at every prior. -/
theorem zero_regret_exact_joint_recovery {c Δ : ℝ} (hc : 0 < c)
    (π : FinDist Bool) (P Q : Bool → FinDist Bool)
    (h0 : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ 0)
    (hΔ : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ Δ) :
    tv (joint π P) (joint π Q) = 0
      ∧ tv (joint π P) (joint π Q) ≤ Real.sqrt (Δ / c) :=
  ⟨tv_joint_eq_zero_of_regret_le_zero hc π P Q h0,
    tv_joint_le_sqrt_of_regret_uniform hc π P Q hΔ⟩

/-- Positive control: log regret contracts under garbling (log-sum), the
budget transfers to the coarse laws, and coarse TV is within `√(Δ / 2)`. -/
theorem log_regret_contracts {Δ : ℝ} (K : Bool → FinDist Bool)
    (μ ν : FinDist Bool) (hsupp : ∀ y, ν y = 0 → μ y = 0)
    (hΔ : logRegret μ ν ≤ Δ) :
    logRegret (garble K μ) (garble K ν) ≤ logRegret μ ν
      ∧ logRegret (garble K μ) (garble K ν) ≤ Δ
      ∧ tv (garble K μ) (garble K ν) ≤ Real.sqrt (Δ / 2)
      ∧ 0 ≤ logRegret μ ν :=
  ⟨logRegret_garble_le K μ ν hsupp,
    logRegret_garble_le_of_le K μ ν hsupp hΔ,
    tv_garble_le_sqrt_of_logRegret K μ ν hsupp hΔ,
    logRegret_nonneg_of_support μ ν hsupp⟩

/-- Boundary controls: identity kernel attains equality in log-regret data
processing; constant kernel collapses log regret to zero; self-regret is
zero even with zero-mass outcomes. -/
theorem log_regret_boundaries (μ ν ν₀ : FinDist Bool) :
    logRegret (garble FinDist.pure μ) (garble FinDist.pure ν) = logRegret μ ν
      ∧ logRegret (garble (fun _ => ν₀) μ) (garble (fun _ => ν₀) ν) = 0
      ∧ logRegret μ μ = 0 :=
  ⟨logRegret_garble_pure μ ν, logRegret_garble_const ν₀ μ ν, logRegret_self μ⟩

/-- Falsifier control: without the support hypothesis garbling can strictly
increase log regret, so the hypothesis in `logRegret_garble_le` is essential.
Contrast Brier regret, which fails to contract even with support
(`brierRegret_not_contracts`). -/
theorem log_regret_support_essential :
    ∃ (K : Bool → FinDist Bool) (μ ν : FinDist Bool),
      (¬ ∀ y, ν y = 0 → μ y = 0)
        ∧ logRegret μ ν < logRegret (garble K μ) (garble K ν) :=
  logRegret_garble_support_necessary

end MathEconLibTest.FinDistGarblingKernel
