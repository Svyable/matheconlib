/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Adaptive path divergence through the public import

Compile-time pins for `MathEconLib.Probability.FinDist.PathDivergence`, reached only through the
public root `MathEconLib`: the adaptive path chain rule in `ℝ≥0∞` and `ℝ`, the exact
reachable-history support condition, and the trajectory payoff certificates. The two-stage
boundary and falsifier examples live in `FinDistKullbackLeiblerChainRulePublicImport`; the path
chain rule reduces to them one date at a time.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability
open scoped ENNReal

/-! ### Public-import pins -/

section PathPins

variable {A : ℕ → Type} [∀ t, Fintype (A t)]

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    FinDist.klDiv (FinDist.pathLaw p n) (FinDist.pathLaw q n) =
      ∑ t ∈ Finset.range n, FinDist.expectedStepKL p q t :=
  FinDist.klDiv_pathLaw p q n

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    FinDist.klDiv (FinDist.pathLaw p n) (FinDist.pathLaw q n) ≠ ⊤ ↔
      ∀ t < n, ∀ h ∈ (FinDist.pathLaw p t).support, (p t h).support ⊆ (q t h).support :=
  FinDist.klDiv_pathLaw_ne_top_iff p q n

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (FinDist.pathLaw p n).support ⊆ (FinDist.pathLaw q n).support) :
    FinDist.klDivReal (FinDist.pathLaw p n) (FinDist.pathLaw q n) h =
      ∑ t ∈ Finset.range n,
        (FinDist.pathLaw p t).expect fun x ↦ (FinDist.klDiv (p t x) (q t x)).toReal :=
  FinDist.klDivReal_pathLaw p q n h

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (FinDist.pathLaw p n).support ⊆ (FinDist.pathLaw q n).support)
    {U : PathHistory A n → ℝ} {d : ℝ} (hU : ∀ x y, U x - U y ≤ d) :
    |(FinDist.pathLaw p n).expect U - (FinDist.pathLaw q n).expect U| ≤
      d * Real.sqrt ((∑ t ∈ Finset.range n,
        (FinDist.pathLaw p t).expect fun x ↦ (FinDist.klDiv (p t x) (q t x)).toReal) / 2) :=
  FinDist.abs_expect_pathLaw_sub_le p q n h hU

example (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ t < n, ∀ x ∈ (FinDist.pathLaw p t).support,
      FinDist.klDiv (p t x) (q t x) ≤ ENNReal.ofReal ε)
    {U : PathHistory A n → ℝ} {d : ℝ} (hU : ∀ x y, U x - U y ≤ d) :
    |(FinDist.pathLaw p n).expect U - (FinDist.pathLaw q n).expect U| ≤
      d * Real.sqrt (n * ε / 2) :=
  FinDist.abs_expect_pathLaw_sub_le_of_forall_klDiv_le p q n hε hstep hU

end PathPins
