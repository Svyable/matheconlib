/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLib

/-!
# Expected utility API pins

Check the public theorem statements through the library umbrella.
-/

set_option linter.privateModule false

namespace MathEconLib.Decision.Tests

open MathEconLib.Probability MathEconLib.Preferences MathEconLib.Decision

section Pins

variable {Z : Type*} [Fintype Z] (R : Preference (FinDist Z)) (v w : Z → ℝ)

example : HasExpectedUtilityRepresentation R ↔
    ∃ v : Z → ℝ, R.IsRepresentedBy fun p => p.expect v :=
  Iff.rfl

example : IsMixtureIndependent R ↔ ∀ (p q r : FinDist Z) (α : unitInterval), 0 < (α : ℝ) →
    (q ≼[R] p ↔ FinDist.mixture α q r ≼[R] FinDist.mixture α p r) :=
  isMixtureIndependent_iff

example : IsMixtureContinuous R ↔ ∀ p q r : FinDist Z, q ≺[R] p → r ≺[R] q →
    ∃ α : unitInterval, 0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ q ~[R] FinDist.mixture α p r :=
  isMixtureContinuous_iff

example (h : R.IsRepresentedBy fun p => p.expect v) : IsMixtureIndependent R :=
  isMixtureIndependent_of_isRepresentedBy h

example (h : R.IsRepresentedBy fun p => p.expect v) : IsMixtureContinuous R :=
  isMixtureContinuous_of_isRepresentedBy h

example (h : R.IsRepresentedBy fun p => p.expect v) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    R.IsRepresentedBy fun p => p.expect fun z => a * v z + b :=
  isRepresentedBy_expect_mul_add h ha b

example (hv : R.IsRepresentedBy fun p => p.expect v) (hw : R.IsRepresentedBy fun p => p.expect w) :
    ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ z, w z = a * v z + b :=
  exists_eq_mul_add_of_isRepresentedBy hv hw

example [DecidableEq Z] (R : CompletePreference (FinDist Z))
    (hC : IsMixtureContinuousOn degenerate R.toPreference)
    (hDB : IsMixtureIndependentOn degenerate binary R.toPreference)
    (hBD : IsMixtureIndependentOn binary degenerate R.toPreference) :
    HasExpectedUtilityRepresentation R.toPreference :=
  hasExpectedUtilityRepresentation_of_isMixtureContinuousOn_of_isMixtureIndependentOn hC hDB hBD

example [DecidableEq Z] (R : CompletePreference (FinDist Z))
    (hC : IsMixtureContinuousOn degenerate R.toPreference)
    (hDD : IsMixtureIndependentOn degenerate degenerate R.toPreference)
    (hS : ∀ (z : Z), ∀ q ∈ (binary : Set (FinDist Z)), FinDist.pure z ~[R] q →
      ∀ (r : FinDist Z) (α : unitInterval), 0 < (α : ℝ) →
        FinDist.mixture α (FinDist.pure z) r ~[R] FinDist.mixture α q r) :
    HasExpectedUtilityRepresentation R.toPreference :=
  hasExpectedUtilityRepresentation_of_isMixtureContinuousOn_of_mixture_antisymmRel hC hDD hS

example [DecidableEq Z] (hDB : IsMixtureIndependentOn degenerate binary R)
    (hBD : IsMixtureIndependentOn binary degenerate R) {z : Z} {q : FinDist Z}
    (hq : q ∈ (binary : Set (FinDist Z))) (hzq : FinDist.pure z ~[R] q) (r : FinDist Z)
    {α : unitInterval} (hα : 0 < (α : ℝ)) :
    FinDist.mixture α (FinDist.pure z) r ~[R] FinDist.mixture α q r :=
  hDB.mixture_antisymmRel_of_pure_antisymmRel hBD hq hzq r hα

example [DecidableEq Z]
    (hS : ∀ (z : Z), ∀ q ∈ (binary : Set (FinDist Z)), FinDist.pure z ~[R] q →
      ∀ (r : FinDist Z) (α : unitInterval), 0 < (α : ℝ) →
        FinDist.mixture α (FinDist.pure z) r ~[R] FinDist.mixture α q r)
    (m : Z → FinDist Z) (T : Finset Z) (hm : ∀ z, FinDist.pure z ~[R] m z)
    (hmB : ∀ z, m z ∈ (binary : Set (FinDist Z))) (hmT : ∀ z y, (m z).pmf y ≠ 0 → y ∈ T)
    (hT : ∀ t ∈ T, m t = FinDist.pure t) (p : FinDist Z) :
    p ~[R] FinDist.finMixture p m :=
  antisymmRel_finMixture_of_mixture_antisymmRel hS m T hm hmB hmT hT p

example (R : CompletePreference (FinDist Z)) :
    HasExpectedUtilityRepresentation R.toPreference ↔
      IsMixtureContinuous R.toPreference ∧ IsMixtureIndependent R.toPreference :=
  hasExpectedUtilityRepresentation_iff_isMixtureContinuous_and_isMixtureIndependent

end Pins

end MathEconLib.Decision.Tests
