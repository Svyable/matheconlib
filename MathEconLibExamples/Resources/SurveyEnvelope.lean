/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.InformationEnvelope
public import MathEconLibExamples.Resources.Survey

/-!
# Geological surveys with bounded conditional prospect values
-/

@[expose] public section

namespace MathEconLibExamples.Survey

open MathEconLib.Probability

variable {G Y : Type*} [Fintype G] [Fintype Y]
  (d : FinDist Y) (Q : Y → FinDist G) (net : G → ℝ)

/-- A survey attains the maximal peak fee at its mean and range exactly
when every possible report forecasts an endpoint prospect value. -/
theorem peak_extremal_iff {L U : ℝ} (hl : L < threshold d Q net)
    (hu : threshold d Q net < U)
    (hx : ∀ y ∈ d.support, L ≤ prospect (Q y) net ∧ prospect (Q y) net ≤ U) :
    (U - L) * gain d Q net (threshold d Q net) =
      (U - threshold d Q net) * (threshold d Q net - L) ↔
      ∀ y ∈ d.support, prospect (Q y) net = L ∨ prospect (Q y) net = U := by
  rw [← d.endpointGap_zero_iff (fun y ↦ prospect (Q y) net) hl hu hx]
  unfold FinDist.endpointGap FinDist.disclosureGain gain informed
  rw [← threshold_eq, sub_self, max_self, sub_zero, add_zero, sub_eq_zero, eq_comm]

/-- The mean and the range bound the survey fee uniformly in the drilling
cost, including costs outside the range of conditional prospect values. -/
theorem gain_le_endpoint {L U : ℝ} (hne : L < U)
    (hx : ∀ y ∈ d.support, L ≤ prospect (Q y) net ∧ prospect (Q y) net ≤ U) (c : ℝ) :
    gain d Q net c ≤
      (U - threshold d Q net) * (threshold d Q net - L) / (U - L) := by
  let X := fun y ↦ prospect (Q y) net
  have hl : L ≤ d.expect X := by
    rw [← d.expect_const L]
    exact d.expect_mono_of_support _ _ fun y hy ↦ (hx y hy).1
  have hu : d.expect X ≤ U := by
    rw [← d.expect_const U]
    exact d.expect_mono_of_support _ _ fun y hy ↦ (hx y hy).2
  apply (gain_le_peak d Q net c).trans
  have h := d.disclosureGain_le X hl hu hne hx
  rw [sub_self, max_self, sub_zero] at h
  unfold gain informed
  rw [threshold_eq]
  exact h

end MathEconLibExamples.Survey
