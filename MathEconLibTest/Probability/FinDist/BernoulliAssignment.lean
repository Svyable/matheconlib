/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib

/-!
# Bernoulli assignment through the public library import

The fair-law test matches the construction in #2100. Deterministic
arms are valid laws, and a paired response checks the real-module
rather than only scalar expectation.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.Probability.BernoulliAssignment

variable {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℝ V]

/-- The shared law at one half is exactly the fair trial construction. -/
theorem fair_law (d : FinDist I) :
    d.bernoulliAssignment (fun _ ↦ (⟨1 / 2, by norm_num⟩ : unitInterval)) =
      (by
        classical
        exact FinDist.finMixture d (fun i ↦
          (FinDist.mixture ⟨1 / 2, by norm_num⟩ (FinDist.pure true) (FinDist.pure false)).map
            (fun b ↦ (i, b)))) := by
  classical
  rfl

/-- At propensity zero only the false arm contributes. -/
theorem expect_zero (d : FinDist I) (f : I × Bool → V) :
    (d.bernoulliAssignment (fun _ ↦ 0)).expect f = d.expect (fun i ↦ f (i, false)) := by
  rw [FinDist.expect_bernoulliAssignment]
  simp

/-- At propensity one only the true arm contributes. -/
theorem expect_one (d : FinDist I) (f : I × Bool → V) :
    (d.bernoulliAssignment (fun _ ↦ 1)).expect f = d.expect (fun i ↦ f (i, true)) := by
  rw [FinDist.expect_bernoulliAssignment]
  simp

/-- A joint employment-and-earnings style response is averaged coordinatewise. -/
theorem fair_vector_response :
    ((FinDist.pure (0 : Fin 1)).bernoulliAssignment
      (fun _ ↦ (⟨1 / 2, by norm_num⟩ : unitInterval))).expect
      (fun z ↦ if z.2 then ((4 : ℝ), (6 : ℝ)) else (2, 0)) = (3, 3) := by
  rw [FinDist.expect_bernoulliAssignment, FinDist.expect_pure]
  apply Prod.ext <;> norm_num [Prod.smul_mk]

end MathEconLibTest.Probability.BernoulliAssignment
