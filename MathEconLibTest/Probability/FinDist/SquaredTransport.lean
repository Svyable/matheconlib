/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileSquaredTransport

/-! # Squared transport regression checks -/

open MathEconLib.Probability
open MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

#print axioms FinDist.squaredCost_le
#print axioms FinDist.quantile_squared_optimal
#print axioms loss_le_squaredCost
#print axioms isFit_iff_transport

-- Reversing the target preserves its equal-mass law but loses optimality.
example : ((0 - 1 : ℝ)^2 + (2 - 3 : ℝ)^2) / 2 = 1 ∧
    ((0 - 3 : ℝ)^2 + (2 - 1 : ℝ)^2) / 2 = 5 := by norm_num

-- A constant donor curve is allowed for every rank law, including empty bins.
example {C K : Type*} [Fintype C] [Fintype K] [LinearOrder K]
    (μ : FinDist K) (w : FinDist C) (a : C → ℝ) (y : K → ℝ) (hy : Monotone y)
    (q : FinDist K) (u v : K → ℝ)
    (hu : ∀ f : ℝ → ℝ, μ.expect (fun _ ↦ f (w.expect a)) = q.expect (fun j ↦ f (u j)))
    (hv : ∀ f : ℝ → ℝ, μ.expect (fun k ↦ f (y k)) = q.expect (fun j ↦ f (v j))) :
    loss μ (fun c _ ↦ a c) y w ≤ q.expect (fun j ↦ (u j - v j)^2) :=
  loss_le_squaredCost μ (fun c _ ↦ a c) y w (fun _ _ _ _ ↦ le_rfl) hy q u v hu hv
