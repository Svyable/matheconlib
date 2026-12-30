/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Shaping-necessity signatures, boundary cases, and dead-form controls

Signature pins for the departure-state value-shift characterization, the
zero-discount boundary, one concrete two-state instance, and the algebraic
cores of the two dead forms (per-problem completeness and
action-dependent discount), which are false and must stay unprovable.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.ShapingNecessity

variable {S : Type*} [Fintype S]

/-- The headline characterization, at its exact statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (Φ : S → ℝ) (F : S → S → ℝ) :
    (∀ (P : StochasticKernel S) (c : S → ℝ),
        P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) =
          P.valueOf β hb hb1 c - Φ) ↔
      IsPotentialDifference β Φ F :=
  StochasticKernel.valueOf_shaped_eq_sub_iff β hb hb1 Φ F

/-- Sufficiency direction, at its exact statement. -/
example (P : StochasticKernel S) (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (hF : IsPotentialDifference β Φ F) (c : S → ℝ) :
    P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) =
      P.valueOf β hb hb1 c - Φ :=
  P.valueOf_shaped_eq_sub β hb hb1 hF c

/-- Pairwise invariance, at its exact statement. -/
example (P Q : StochasticKernel S) (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (hF : IsPotentialDifference β Φ F) (c : S → ℝ) :
    P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) -
        Q.valueOf β hb hb1 (fun s => c s + Q.shapingMean F s) =
      P.valueOf β hb hb1 c - Q.valueOf β hb hb1 c :=
  P.valueOf_shaped_sub_eq β hb hb1 hF Q c

/-- The bridge to a finite Markov decision problem, at its exact
statement. -/
example (D : FiniteMarkovDecisionProblem Bool Bool) (π : Bool → Bool)
    (β : Bool → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    {Φ : Bool → ℝ} {F : Bool → Bool → ℝ} (hF : IsPotentialDifference β Φ F)
    (r : Bool → ℝ) :
    (D.stochasticKernel π).valueOf β hb hb1
        (fun s => r s + D.expectedContinuation (F s) s (π s)) =
      (D.stochasticKernel π).valueOf β hb hb1 r - Φ :=
  D.valueOf_policy_shaped_eq_sub π β hb hb1 hF r

/-- Boundary case `β = 0`: the evaluation map ignores the continuation,
so the value of every reward vector is the vector itself. -/
example (P : StochasticKernel Bool) (c : Bool → ℝ) :
    P.valueOf (fun _ => 0) (b := 0) (fun _ => le_rfl) zero_lt_one c = c := by
  symm
  apply P.eq_valueOf
  funext s
  rw [P.evalMap_apply]
  simp

private noncomputable def half : ℝ≥0 := 1 / 2

private theorem half_lt_one : half < 1 := by norm_num [half]

private def Φbool : Bool → ℝ :=
  fun s => if s then 2 else 1

private noncomputable def Fbool : Bool → Bool → ℝ :=
  fun s s' => (half : ℝ) * Φbool s' - Φbool s

/-- Concrete instance: the Dirac kernel on `Bool`, constant discount
`1/2`, and the shaping function built from `Φbool` by the potential
formula is shifted by exactly `Φbool`. -/
example (c : Bool → ℝ) :
    (StochasticKernel.dirac false true).valueOf (fun _ => half) (b := half)
        (fun _ => le_rfl) half_lt_one
        (fun s => c s +
          (StochasticKernel.dirac false true).shapingMean Fbool s) =
      (StochasticKernel.dirac false true).valueOf (fun _ => half) (b := half)
        (fun _ => le_rfl) half_lt_one c - Φbool :=
  (StochasticKernel.dirac false true).valueOf_shaped_eq_sub _ _
    half_lt_one (fun _ _ => rfl) c

/-- Dead form 1 (algebraic core): at `β = 1` the potential equations for
the two-state single-policy cycle with `F 0 1 = 1` and `F 1 0 = 0` are
`Φ 1 - Φ 0 = 1` and `Φ 0 - Φ 1 = 0`, which sum to `0 = 1`.  The cycle's
only policy is vacuously optimal, so per-problem policy invariance
cannot force a potential. -/
example : ¬ ∃ Φ : Fin 2 → ℝ, Φ 1 - Φ 0 = 1 ∧ Φ 0 - Φ 1 = 0 := by
  rintro ⟨Φ, h1, h2⟩
  linarith

/-- Dead form 2 (algebraic core): with action-dependent discount, one
transition `(s, s')` with `Φ s' = 2` and `Φ s = 0` would need shaping
value `0 * 2 - 0 = 0` under one action and `(1 / 2) * 2 - 0 = 1` under
the other; no single state-only value `F s s'` exists. -/
example : ¬ ∃ x : ℝ, x = (0 : ℝ) * 2 - 0 ∧ x = (1 / 2 : ℝ) * 2 - 0 := by
  rintro ⟨x, h1, h2⟩
  linarith

end MathEconLibTest.ShapingNecessity
