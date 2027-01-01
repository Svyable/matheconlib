/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.SignedExposureCancellation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Exact signed-exposure controls -/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLibExamples.SignedExposure

namespace MathEconLibTest.SignedExposure

/-- Constant same-sign positions saturate both the pointwise and mean bounds. -/
theorem sharp_residual :
    let x : Unit → Fin 2 → ℝ := fun _ _ ↦ 1
    let μ : FinDist Unit := FinDist.pure ()
    (μ.expect fun ω ↦ residual Finset.univ (x ω)) ^ 2 =
      (2 : ℝ) * (μ.expect fun ω ↦ gross Finset.univ (x ω)) *
        (μ.expect fun ω ↦ net (x ω) ^ 2) := by
  norm_num [FinDist.expect_pure, MathEconLibExamples.SignedExposure.residual,
    gross, net, Fin.sum_univ_two]

/-- Arbitrarily large gross risk can be hidden by perfectly offsetting positions. -/
theorem opposite_positions (a : ℝ) :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then a else -a
    net x = 0 ∧ gross Finset.univ x = 2 * a ^ 2 ∧
      cross x = -(2 * a ^ 2) := by
  intro x
  have hn : net x = 0 := by simp [net, x, Fin.sum_univ_two]
  have hg : gross Finset.univ x = 2 * a ^ 2 := by
    simp [gross, x, two_mul]
  have h := net_sq_eq_gross_add_cross x
  rw [hn, hg] at h
  exact ⟨hn, hg, by linarith⟩

/-- Both endpoints of the cancellation ratio are attained in finite deterministic portfolios. -/
theorem ratio_endpoints :
    let μ : FinDist Unit := FinDist.pure ()
    let x : Unit → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else -1
    let y : Unit → Fin 2 → ℝ := fun _ _ ↦ 1
    μ.expect (fun ω ↦ cross (x ω)) / μ.expect (fun ω ↦ gross Finset.univ (x ω)) = -1 ∧
      μ.expect (fun ω ↦ cross (y ω)) / μ.expect (fun ω ↦ gross Finset.univ (y ω)) =
        -1 + 4 / μ.expect (fun ω ↦ gross Finset.univ (y ω)) := by
  intro μ x y
  rw [expect_cross_eq, expect_cross_eq]
  norm_num [μ, x, y, FinDist.expect_pure, net, gross, Fin.sum_univ_two]

/-- Exact neutrality need not extend to an unobserved state. -/
theorem null_state :
    let x : Bool → Fin 1 → ℝ := fun ω _ ↦ if ω then 1 else 0
    let μ : FinDist Bool := FinDist.pure false
    μ.expect (fun ω ↦ net (x ω) ^ 2) = 0 ∧ net (x true) = 1 := by
  norm_num [FinDist.expect_pure, net, Fin.sum_univ_one]

/-- Zero exposure has zero denominator, so no ratio interpretation is licensed. -/
theorem zero_gross :
    (FinDist.pure ()).expect (fun _ ↦ gross (Finset.univ : Finset (Fin 2)) (fun _ ↦ 0)) = 0 := by
  norm_num [FinDist.expect_pure, gross]

end MathEconLibTest.SignedExposure
