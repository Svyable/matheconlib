/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.SquaredTransport
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileFit
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePanel

/-!
# Squared transport interpretation of the rank-grid fit

The shared ranks attain the minimum for the represented payoff laws.
For empirical quantiles, exact integration requires the full common refinement.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

universe r

variable {C J : Type*} {K : Type r} [Fintype C] [Fintype K] [Fintype J]
    (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C)

/-- The common rank coupling realizes the estimator's objective exactly. -/
theorem loss_eq_squaredCost :
    loss μ x y w = μ.expect (fun k ↦ (barycenter w x k - y k)^2) := by
  simp only [loss, barycenter, FinDist.expect, smul_eq_mul, FinDist.pmf_eq_coe]

variable [LinearOrder K]

/-- No other finite pairing of the two payoff laws reduces the rank-grid loss. -/
theorem loss_le_squaredCost (hx : ∀ c, Monotone (x c)) (hy : Monotone y)
    (q : FinDist J) (u v : J → ℝ)
    (hu : ∀ f : ℝ → ℝ, μ.expect (fun k ↦ f (barycenter w x k)) = q.expect (fun j ↦ f (u j)))
    (hv : ∀ f : ℝ → ℝ, μ.expect (fun k ↦ f (y k)) = q.expect (fun j ↦ f (v j))) :
    loss μ x y w ≤ q.expect (fun j ↦ (u j - v j)^2) := by
  rw [loss_eq_squaredCost]
  refine FinDist.squaredCost_le μ q (barycenter w x) y u v ?_ hu hv
  intro i j _ _ h
  exact hy ((lt_of_not_ge fun hji ↦ h.not_ge (monotone_barycenter w x hx hji)).le)

/-- Fitting over donor weights is equivalent to optimizing jointly over donor
weights and finite couplings of the resulting payoff laws. -/
theorem isFit_iff_transport (hx : ∀ c, Monotone (x c)) (hy : Monotone y) :
    IsFit μ x y w ↔ ∀ (z : FinDist C) (A : Type r) [Fintype A] (q : FinDist A)
      (u v : A → ℝ),
      (∀ f : ℝ → ℝ, μ.expect (fun k ↦ f (barycenter z x k)) = q.expect (fun j ↦ f (u j))) →
      (∀ f : ℝ → ℝ, μ.expect (fun k ↦ f (y k)) = q.expect (fun j ↦ f (v j))) →
      loss μ x y w ≤ q.expect (fun j ↦ (u j - v j)^2) := by
  constructor
  · intro hw z A inst q u v hu hv
    exact (hw z).trans (loss_le_squaredCost μ x y z hx hy q u v hu hv)
  · intro h z
    rw [loss_eq_squaredCost μ x y z]
    exact h z K μ (barycenter z x) y (fun _ ↦ rfl) (fun _ ↦ rfl)

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
