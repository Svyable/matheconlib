/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.LeeBounds
public import MathEconLib.Probability.FinDist.TrimmingTransport
import Mathlib.Tactic.Linarith

/-!
# Transport stability of finite Lee bounds

For two data sets with the same positive retained fraction and the same
recorded control mean, a coupling of the recorded treated laws controls the
change of both endpoints by its expected absolute payoff discrepancy divided
by the retained fraction. The identified set expands by at most that amount.

This is a stability result for the population-law identified set of #1612;
it is not an estimate of the sampling error or a model of selection changes.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.LeeBounds

open MathEconLib.Identification MathEconLib.Probability

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [Fintype A]

/-- At a fixed retained fraction and control mean, any coupling between
the two recorded treated outcome laws gives a rigorous interval containing
the first full Lee identified set, using the second interval's endpoints. -/
theorem identifiedSet_transport_subset (f : Y → ℝ)
    (a b : FinDist (Option Y) × FinDist (Option Y))
    (ha₀ : 0 < a.1.probEvent recorded) (ha : a.1.probEvent recorded ≤ a.2.probEvent recorded)
    (hb₀ : 0 < b.1.probEvent recorded) (hb : b.1.probEvent recorded ≤ b.2.probEvent recorded)
    (hratio : a.1.probEvent recorded / a.2.probEvent recorded =
      b.1.probEvent recorded / b.2.probEvent recorded)
    (hcontrol : (a.1.conditionalOn recorded ha₀).expect (payoff f) =
      (b.1.conditionalOn recorded hb₀).expect (payoff f))
    (J : FinDist A) (φ ψ : A → Option Y)
    (hφ : J.map φ = a.2.conditionalOn recorded (ha₀.trans_le ha))
    (hψ : J.map ψ = b.2.conditionalOn recorded (hb₀.trans_le hb)) :
    let r := b.1.probEvent recorded / b.2.probEvent recorded
    let m := (b.1.conditionalOn recorded hb₀).expect (payoff f)
    let d := b.2.conditionalOn recorded (hb₀.trans_le hb)
    let e := J.expect (fun z => |payoff f (φ z) - payoff f (ψ z)|) / r
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f) a ⊆
      Set.Icc (d.bottomMass (payoff f) r / r - m - e)
        ((d.expect (payoff f) - d.bottomMass (payoff f) (1 - r)) / r - m + e) := by
  dsimp only
  have h := identifiedSet_alwaysEffect f a ha₀ ha
  dsimp only at h
  rw [h, hratio, hcontrol]
  have hr : b.1.probEvent recorded / b.2.probEvent recorded ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hb₀ (hb₀.trans_le hb), (div_le_one (hb₀.trans_le hb)).mpr hb⟩
  have ht := FinDist.trimmed_means_transport J φ ψ (payoff f) (payoff f) hr
  rw [hφ, hψ] at ht
  intro x hx
  have hl := (abs_le.mp ht.1).1
  have hu := (abs_le.mp ht.2).2
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end MathEconLib.Examples.Econometrics.LeeBounds
