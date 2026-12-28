/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Regression for the extended distortion premium and Gibbs policy improvement.

* Two states, reference row `pure false` everywhere, distortion `pure true` everywhere: the
  distortion charges an outcome the reference never visits, so its premium is `⊤` at every state.
* In any finite model the Gibbs row of the robust value has zero extended premium.
* Policy iteration started at the robust value stays there. -/

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.RectangularRobustEvaluation
open MathEconLib.DynamicProgramming.EntropyPenalizedControl
open scoped NNReal ENNReal

set_option linter.privateModule false

noncomputable section

namespace MathEconLibTest.EntropyPenalizedImprovement

private def β : ℝ≥0 := 1 / 2

private theorem hβ0 : 0 < β := by rw [← NNReal.coe_pos]; simp [β]

private def P₀ (_ : Bool) : FinDist Bool := FinDist.pure false
private def q₀ (_ : Bool) : FinDist Bool := FinDist.pure true

private theorem not_supported (s : Bool) : ¬ (q₀ s).support ⊆ (P₀ s).support := by
  intro h
  have hmem : true ∈ (q₀ s).support := by
    rw [FinDist.mem_support]
    simp [q₀]
  have := (FinDist.mem_support _).1 (h hmem)
  simp [P₀] at this

/-- An off-support distortion costs infinity at every state. -/
example (v : Bool → ℝ) (s : Bool) : distortionPremium P₀ q₀ 1 β v s = ⊤ :=
  distortionPremium_eq_top_self P₀ β hβ0 q₀ v (not_supported s)

/-- The Gibbs row of the robust value has zero extended premium. -/
example {S : Type*} [Fintype S] (P : S → FinDist S) (r : S → ℝ) {γ : ℝ} (b : ℝ≥0)
    (hγ : 0 < γ) (hb : b < 1) (s : S) :
    distortionPremium P (gibbsRow P γ (robustValue P r b hγ hb)) γ b
      (robustValue P r b hγ hb) s = 0 := by
  rw [distortionPremium_eq_ofReal P r b hγ hb _ (gibbsRow_isSupported P γ _) s,
    distortionValue_gibbsRow P r b hγ hb, sub_self, ENNReal.ofReal_zero]

/-- Policy iteration started at the robust value stays at the robust value. -/
example {S : Type*} [Fintype S] (P : S → FinDist S) (r : S → ℝ) {γ : ℝ} (b : ℝ≥0)
    (hγ : 0 < γ) (hb : b < 1) (n : ℕ) :
    gibbsPolicyIteration P r γ b hb (robustValue P r b hγ hb) n = robustValue P r b hγ hb := by
  have h := norm_gibbsPolicyIteration_sub_le P r b hγ hb
    (fun s ↦ (congrFun (robustStep_robustValue P r b hγ hb) s).le) n
  rw [sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end MathEconLibTest.EntropyPenalizedImprovement

/-! Public-import pins. -/

#check @distortionPremium_eq_top
#check @gibbsPolicyIteration_spec

#print axioms distortionPremium_eq_ofReal
#print axioms distortionPremium_eq_top
#print axioms gibbsPolicyIteration_spec
#print axioms norm_gibbsPolicyIteration_sub_le
