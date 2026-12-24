/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BeliefState

/-!
# Frozen source tests for the definitions under the belief-state reduction

The frozen half of a fidelity ledger in the style of the Golden Library verification
method (Anthropic and David Jordan, December 2026). Tests are derived from the sources
and stated against arbitrary candidates; `BeliefLedger.lean` checks the library
definitions of `MathEconLib.DynamicProgramming.BeliefState` against them and shows that
planted wrong definitions fail them.

Before freezing, the fields of `BeliefState.Model` and `StochasticBellman.Model` and the
declaration signatures were read. A signature-listing script also printed the
equation-compiler bodies of `massValue`, `policyValue` and `beliefValue`; the ledger
records those three entries as frozen after their bodies were seen.

Sources.
* [Å] K. J. Åström, *Optimal control of Markov processes with incomplete state
  information*, J. Math. Anal. Appl. 10 (1965), 174–205: the posterior belief is a
  sufficient statistic and carries the Bellman recursion.
* [SS] R. D. Smallwood and E. J. Sondik, *The optimal control of partially observable
  Markov processes over a finite horizon*, Oper. Res. 21 (1973), 1071–1088: with the
  observation drawn after the transition from `q(y | a, x')`,
  `Pr(y | b, a) = ∑_{x'} ∑ₓ b(x) p(x' | x, a) q(y | a, x')`, the Bayes update
  `b'(x') ∝ ∑ₓ b(x) p(x' | x, a) q(y | a, x')`, and
  `Vₙ₊₁(b) = maxₐ [∑ₓ b(x) r(x, a) + β ∑ᵧ Pr(y | b, a) Vₙ(b')]`, `V₀ = 0`.
* [Be] D. P. Bertsekas, *Dynamic Programming and Optimal Control*, Vol. I, 3rd ed.,
  Athena, 2005, §5.1: policies act on the information vector of past actions and
  observations, and a policy's expected value follows the same timing.
* [Bl] D. Blackwell, *Equivalent comparisons of experiments*, Ann. Math. Statist. 24
  (1953), 265–272: a garbling passes the signal through a Markov kernel.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.BeliefState.Fidelity

open MathEconLib.Probability NNReal

abbrev X := Bool

abbrev Act := Bool

abbrev Y := Bool

abbrev M := Model X Act Y

/-- [SS] Predicted law of the next hidden state, written out from the source. -/
def srcPredict (P : M) (b : FinDist X) (a : Act) (x' : X) : ℝ :=
  ∑ x, b.pmf x * (P.row x a).pmf x'

/-- [SS] Joint mass of the next state `x'` and the signal `y`. -/
def srcJoint (P : M) (b : FinDist X) (a : Act) (y : Y) (x' : X) : ℝ :=
  srcPredict P b a x' * (P.signal a x').pmf y

/-- [SS] Probability of the signal `y`. -/
def srcSignal (P : M) (b : FinDist X) (a : Act) (y : Y) : ℝ :=
  ∑ x', srcJoint P b a y x'

/-! ### A test model

The hidden state never moves. The signal reports it correctly with probability `3/4`.
Action `true` pays `+1` in state `true` and `-1` in state `false`; action `false` pays
`0`. Both actions are feasible. -/

/-- The law with mass `p` on `true`. -/
noncomputable def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist Bool :=
  ⟨fun x ↦ if x then p else 1 - p, fun x ↦ by cases x <;> simp [h0, h1],
    by simp⟩

/-- The uniform prior. -/
noncomputable def half : FinDist Bool := coin (1 / 2) (by norm_num) (by norm_num)

/-- The test model. -/
noncomputable def testM : M where
  menu := Finset.univ
  available := Finset.univ_nonempty
  reward x a := if a then (if x then 1 else -1) else 0
  row x _ := FinDist.pure x
  signal _ x' := coin (if x' then 3 / 4 else 1 / 4) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)

/-! ### One-step objects -/

/-- [SS] The predicted law is `∑ₓ b(x) p(· | x, a)`. -/
structure PredictSpec (Pr : M → FinDist X → Act → FinDist X) : Prop where
  formula : ∀ P b a x', (Pr P b a).pmf x' = srcPredict P b a x'

/-- [SS] The signal law is `Pr(y | b, a)`. A uniform prior in the test model gives a
uniform signal. -/
structure SignalSpec (Sg : M → FinDist X → Act → FinDist Y) : Prop where
  formula : ∀ P b a y, (Sg P b a).pmf y = srcSignal P b a y
  witness : ∀ a y, (Sg testM half a).pmf y = 1 / 2

/-- [SS] Bayes' rule wherever the signal has positive probability:
`b'(x') Pr(y | b, a) = ∑ₓ b(x) p(x' | x, a) q(y | a, x')`. The source leaves the
posterior after a null signal unspecified. In the test model a `true` report moves the
uniform prior to `(1/4, 3/4)`. -/
structure PosteriorSpec (Po : M → FinDist X → Act → Y → FinDist X) : Prop where
  bayes : ∀ P b a y x', 0 < srcSignal P b a y →
    (Po P b a y).pmf x' * srcSignal P b a y = srcJoint P b a y x'
  witness : ∀ a, (Po testM half a true).pmf true = 3 / 4

/-! ### The posterior recursion -/

/-- [SS] `V₀ = 0` and `Vₙ₊₁(b) = maxₐ [∑ₓ b(x) r(x, a) + β ∑ᵧ Pr(y | b, a) Vₙ(b')]` over
the feasible actions, for any choice of Bayes posteriors `b'`. In the test model with
`β = 1`, one period of information is worth `1/4` at the uniform prior. -/
structure BeliefValueSpec (V : M → ℝ≥0 → ℕ → FinDist X → ℝ) : Prop where
  zero : ∀ P β b, V P β 0 b = 0
  succ : ∀ P β n b (q : Act → Y → FinDist X),
    (∀ a y x', 0 < srcSignal P b a y → (q a y).pmf x' * srcSignal P b a y = srcJoint P b a y x') →
    V P β (n + 1) b = P.menu.sup' P.available fun a ↦
      (∑ x, b.pmf x * P.reward x a) + (β : ℝ) * ∑ y, srcSignal P b a y * V P β n (q a y)
  witness : V testM 1 2 half = 1 / 4

/-! ### Policies on histories -/

/-- [Be, §5.1] A history-dependent randomized policy is feasible when it never puts mass
on an action outside the menu. -/
structure FeasibleSpec (F : M → (List (Act × Y) → FinDist Act) → Prop) : Prop where
  formula : ∀ P σ, F P σ ↔ ∀ h a, a ∉ P.menu → (σ h).pmf a = 0

/-- [Be, §5.1] The value of a history-dependent policy over `n` periods at hidden state
`x` after history `h`: zero for `n = 0`, and otherwise the policy's mixture of the
reward plus the discounted value after the transition, the signal and the extended
history. Histories list `(action, signal)` pairs oldest first. -/
structure PolicyValueSpec
    (W : M → ℝ≥0 → (List (Act × Y) → FinDist Act) → ℕ → List (Act × Y) → X → ℝ) : Prop where
  zero : ∀ P β σ h x, W P β σ 0 h x = 0
  succ : ∀ P β σ n h x, W P β σ (n + 1) h x =
    ∑ a, (σ h).pmf a * (P.reward x a + (β : ℝ) *
      ∑ x', (P.row x a).pmf x' * ∑ y, (P.signal a x').pmf y * W P β σ n (h ++ [(a, y)]) x')

/-- [Å; SS] With a perfectly observed state the signal is the new state itself; menu,
rewards and transitions are those of the observed problem. -/
structure OfObservedSpec
    (Ob : StochasticBellman.Model Bool Act → ∀ menu : Finset Act, menu.Nonempty → M) : Prop where
  menu : ∀ N menu h, (Ob N menu h).menu = menu
  reward : ∀ N menu h, (Ob N menu h).reward = N.reward
  row : ∀ N menu h, (Ob N menu h).row = N.row
  signal : ∀ N menu h a x', (Ob N menu h).signal a x' = FinDist.pure x'

/-! ### Compression and merging -/

/-- [Bl] Garbling the signal through `κ` keeps menu, rewards and transitions and replaces
the signal law by `z ↦ ∑ᵧ q(y | a, x') κ(z | a, y)`. -/
structure CompressSpec (Cm : M → (Act → Y → FinDist Bool) → Model X Act Bool) : Prop where
  menu : ∀ P κ, (Cm P κ).menu = P.menu
  reward : ∀ P κ, (Cm P κ).reward = P.reward
  row : ∀ P κ, (Cm P κ).row = P.row
  signal : ∀ P κ a x' z, ((Cm P κ).signal a x').pmf z =
    ∑ y, (P.signal a x').pmf y * (κ a y).pmf z

/-- [Bl, value of information] With unnormalized cell mass `u`, the act-or-pass decision
earns `max(∑ₓ u(x) f(x), 0)`; merging two cells loses
`actOrPass f u + actOrPass f v - actOrPass f (u + v)`, which is nonnegative. -/
structure ActOrPassSpec (Ap : (X → ℝ) → (X → ℝ) → ℝ) : Prop where
  formula : ∀ f u, Ap f u = max (∑ x, u x * f x) 0

structure MergeLossSpec (Ml : (X → ℝ) → (X → ℝ) → (X → ℝ) → ℝ) : Prop where
  formula : ∀ f u v, Ml f u v =
    max (∑ x, u x * f x) 0 + max (∑ x, v x * f x) 0 - max (∑ x, (u x + v x) * f x) 0

end MathEconLib.DynamicProgramming.BeliefState.Fidelity

end
