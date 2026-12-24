/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Poisson
public import Mathlib.Data.Fin.VecNotation

/-!
# Frozen source tests for the definitions under the Poisson criterion

This file is the frozen half of a fidelity ledger, in the style of the Golden
Library verification method (Anthropic and David Jordan, December 2026): tests
are derived from the textbook source and fixed before the library definition is
read, and each test is stated against an arbitrary *candidate* definition.

The library definitions are checked against these specifications, and planted
wrong definitions are shown to fail them, in `PoissonLedger.lean`.

Sources.
* [N] J. R. Norris, *Markov Chains*, Cambridge University Press, 1997:
  §1.1 (distributions, the one-step law `λP`, Theorem 1.1.3) and
  §1.7 (invariant distributions, `λP = λ`).
* [P] M. L. Puterman, *Markov Decision Processes*, Wiley, 1994, §8.2:
  the average-reward evaluation equation `g + h(s) = r(s) + ∑ⱼ p(j | s) h(j)`.
* [F] W. Feller, *An Introduction to Probability Theory and Its Applications*,
  Vol. I, 3rd ed., Wiley, 1968, Ch. IX (expectation of a finite random variable).

The specifications only mention `FinDist` and its probability mass function `pmf`.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Fidelity

/-- Three states: the smallest size where every test below is nondegenerate. -/
abbrev S := Fin 3

/-- [N, §1.1] A distribution on a finite set is a vector of nonnegative masses
summing to one; every such vector is a distribution, and the masses determine it. -/
structure DistSpec (D : Type) (mass : D → S → ℝ) : Prop where
  nonneg : ∀ μ i, 0 ≤ mass μ i
  total : ∀ μ, ∑ i, mass μ i = 1
  determined : ∀ μ ν, mass μ = mass ν → μ = ν
  every_vector : ∀ p : S → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∃ μ, mass μ = p

/-- [N, §1.1] The unit mass at `i` puts mass one on `i` and zero elsewhere. -/
structure PointSpec (pt : S → FinDist S) : Prop where
  at_self : ∀ i, (pt i).pmf i = 1
  off_self : ∀ i j, j ≠ i → (pt i).pmf j = 0

/-- [F, Ch. IX] The expectation of `f` under masses `μ` is `∑ᵢ μᵢ fᵢ`: it returns
constants, picks out masses on indicators, is linear and is monotone. -/
structure ExpectSpec (E : FinDist S → (S → ℝ) → ℝ) : Prop where
  const : ∀ μ c, E μ (fun _ ↦ c) = c
  indicator : ∀ μ j, E μ (fun i ↦ if i = j then 1 else 0) = μ.pmf j
  add : ∀ μ f g, E μ (f + g) = E μ f + E μ g
  smul : ∀ μ (c : ℝ) f, E μ (c • f) = c * E μ f
  mono : ∀ μ f g, (∀ i, f i ≤ g i) → E μ f ≤ E μ g
  value : ∀ μ : FinDist S, μ.pmf 0 = 1 / 6 → μ.pmf 1 = 1 / 3 → μ.pmf 2 = 1 / 2 →
    E μ ![0, 6, 12] = 8

/-- [N, Theorem 1.1.3] The law after one step is `(λP)ⱼ = ∑ᵢ λᵢ pᵢⱼ`. Starting from
the unit mass at `i` gives row `i`, and the law is affine in the initial masses. -/
structure StepSpec (M : FinDist S → (S → FinDist S) → FinDist S) : Prop where
  formula : ∀ μ P j, (M μ P).pmf j = ∑ i, μ.pmf i * (P i).pmf j
  from_point : ∀ (μ : FinDist S) (P : S → FinDist S) (i : S),
    μ.pmf i = 1 → M μ P = P i

/-- [N, §1.7] `μ` is invariant for `P` when `μP = μ`. Under the identity kernel every
law is invariant; under the three-cycle the uniform law is invariant and a unit
mass is not; when every state jumps to `2` only the unit mass at `2` is invariant. -/
structure InvariantSpec (Inv : (S → FinDist S) → FinDist S → Prop) : Prop where
  formula : ∀ P μ, Inv P μ ↔ ∀ j, ∑ i, μ.pmf i * (P i).pmf j = μ.pmf j
  identity : ∀ (P : S → FinDist S), (∀ i, (P i).pmf i = 1) → ∀ μ, Inv P μ
  cycle_uniform : ∀ (P : S → FinDist S), (∀ i, (P i).pmf (i + 1) = 1) →
    ∀ μ : FinDist S, (∀ i, μ.pmf i = 1 / 3) → Inv P μ
  cycle_point : ∀ (P : S → FinDist S), (∀ i, (P i).pmf (i + 1) = 1) →
    ∀ μ : FinDist S, μ.pmf 0 = 1 → ¬ Inv P μ
  absorb : ∀ (P : S → FinDist S), (∀ i, (P i).pmf 2 = 1) →
    ∀ μ : FinDist S, Inv P μ ↔ μ.pmf 2 = 1

/-- [P, §8.2] `(g, h)` solves the evaluation equation for reward `r` when
`g + h(s) = r(s) + ∑ⱼ p(j | s) h(j)` at every state. A constant reward is solved by
its own value with zero bias. With `0 → 1`, `1` and `2` absorbing and reward
`(5, 2, 2)`, the gain is `2` with bias `(3, 0, 0)`, and gain `0` has no solution. -/
structure EvalSpec (Ev : (S → FinDist S) → (S → ℝ) → ℝ → (S → ℝ) → Prop) : Prop where
  formula : ∀ P r g h, Ev P r g h ↔ ∀ s, g + h s = r s + ∑ j, (P s).pmf j * h j
  constant : ∀ P (c : ℝ), Ev P (fun _ ↦ c) c (fun _ ↦ 0)
  transient : ∀ (P : S → FinDist S), (P 0).pmf 1 = 1 → (P 1).pmf 1 = 1 →
    (P 2).pmf 2 = 1 → Ev P ![5, 2, 2] 2 ![3, 0, 0]
  wrong_gain : ∀ (P : S → FinDist S), (P 0).pmf 1 = 1 → (P 1).pmf 1 = 1 →
    (P 2).pmf 2 = 1 → ∀ h, ¬ Ev P ![5, 2, 2] 0 h

end MathEconLib.Probability.FinDist.Fidelity

end
