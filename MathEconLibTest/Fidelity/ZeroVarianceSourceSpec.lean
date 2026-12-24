/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ZeroVariance
public import MathEconLibTest.Fidelity.PoissonSourceSpec

/-!
# Frozen source tests for the definitions under the zero long-run variance criterion

The frozen half of a fidelity ledger in the style of the Golden Library verification
method (Anthropic and David Jordan, December 2026), committed before the bodies of the
new definitions in `MathEconLib.Probability.FinDist.ZeroVariance` were read. The
definitions shared with the Poisson criterion (`FinDist`, `pure`, `expect`,
`finMixture`, stationarity and the Poisson equation) are already ledgered in
`PoissonSourceSpec`/`PoissonLedger` and are reused, not retested.

Sources.
* [MT] S. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed.,
  Cambridge University Press, 2009, §17.4–17.5: for a solution `ĝ` of the Poisson
  equation the asymptotic variance is the stationary variance of the martingale
  increment, `γ² = E_π[(ĝ(Φ₁) - Pĝ(Φ₀))²] = π(ĝ² - (Pĝ)²)`.
* [Go] M. I. Gordin, *The central limit theorem for stationary processes*, Soviet
  Math. Dokl. 10 (1969), 1174–1176: the martingale approximation behind that formula.
* [Bg] C. Berge, *Graphs and Hypergraphs*, North-Holland, 1973: a function on the arcs of
  a digraph is a potential difference (a tension) exactly when its sum around every
  cycle is zero. Here the charge of a step is the centred reward at the state left.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Fidelity

/-- `P` moves from `a` to `b` with positive probability. -/
def Step (P : S → FinDist S) (a b : S) : Prop := 0 < (P a).pmf b

/-- [Bg] A walk from `i` through positive-probability steps `l`, as a list of the states
after `i`; it ends at the last state and is charged at every state it leaves. -/
def srcEnd (i : S) (l : List S) : S := (i :: l).getLast (List.cons_ne_nil _ _)

def srcCharge (c : S → ℝ) (i : S) (l : List S) : ℝ := ((i :: l).dropLast.map c).sum

