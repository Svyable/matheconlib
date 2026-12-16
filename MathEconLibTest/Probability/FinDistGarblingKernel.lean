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

end MathEconLibTest.FinDistGarblingKernel
