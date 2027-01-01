# Held fixed-policy evaluator prototype (#1112 / #1023)

Design proposal and source-only prototype, not a public interface decision or a
replacement of Arthur's reviewed checkpoint. Main pin
`830ae6b911fd687c33b2ab08622a62d09da98cd5`, Lean 4.36.0,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Bo Cowgill proposed extracting the common update in
[#1112 comment](https://github.com/matheconlib/matheconlib/issues/1112#issuecomment-8272401631).
The existing contraction and comparison proofs in
[#1023](https://github.com/Svyable/matheconlib/blob/003a146e09e8a5e945f202cd2ad0146e89b04bb4/MathEconLib/GameTheory/Strategic/StationaryEvaluation.lean)
and [fork #252](https://github.com/Svyable/matheconlib/blob/bf3b68e9e9a2716797fcabee3388639f29d2a3c7/MathEconLib/DynamicProgramming/StochasticPolicyExperiments.lean)
specialize this same affine map. Both are prior independently authored work by Sven Benson;
Bo supplied the shared placement/design suggestion and checked the two specializations.

## Proposed core

`FixedPolicy.step R K β v`, with reward vector `R : S → ℝ`, native
`K : S → FinDist S`, and nonnegative discount `β : ℝ≥0`.
Fixed-point construction and uniqueness require `β < 1`; the update itself and
monotonicity do not. The value is the unique *unnormalized fixed point*; identifying
it with a normalized behavioral payoff is separate (#1052; Shapley 1953 pp. 1098–1099).

One-sided residual against any trial table v:
if Tv≤v+ε then J≤v+ε/(1−β), even for signed negative ε.
Likewise Tv≥v+ε gives J≥v+ε/(1−β). This includes supersolutions with ε=0.
The proof shifts the trial table by ε/(1−β), then compares using monotone iteration.
Bo's optional replacement by `Monotone.antitone_iterate_of_map_le` is a sensible
later proof cleanup; retain the existing explicit induction in this first held draft.

## Client A — #1023, preserve game-facing signatures

On exact #1023, `StationaryEvaluation.step P σ r β` is definitionally

```lean
FixedPolicy.step (fun s ↦ (FinDist.productD (σ s)).expect (r s))
  (mixedTransitionRow P σ) β
```

Use this to implement `step_contractingWith`, `value`, `step_value`,
`eq_value_of_step_eq`, `dist_value_le`, `step_mono`, `step_add_const`,
`value_le_of_step_le` directly through core declarations. The deviation theorem
is the core upper residual with τ's reward and row, trial v equal to σ's value.
The zero-deviation case is simply the supersolution theorem for τ, as Bo noted.
The current main lacks `StochasticContinuation`; the held test checks the exact
finite-mixture algebra of the game client abstractly, not a compiled #1023 import.
Land #578 then fork #163 arbitrary-player generalization through their own review;
never modify #1023’s protected head in this prototype.

## Client B — fork #252, preserve native MDP signatures

On native current main, `StochasticBellman.policyStep M β π` is definitionally

```lean
FixedPolicy.step (fun s ↦ M.reward s (π s)) (fun s ↦ M.row s (π s)) β
```

The held tests consume this real existing definition. Replace only the duplicated
`policy_contracts`, `policyValue`, `policy_fixed`, `eq_policyValue` when
the independently scoped experiments are ported after placement agreement.
Policy feasibility belongs to the model's menu, not to the evaluator, which is
well-defined for every supplied reward vector and stochastic row.

## Boundaries and adjacent design

One-state reward −1, discount 1/2, trial zero has residual −1 and exact value −2:
the signed bound is attained. At discount one reward zero gives every constant
as a fixed point; reward one has no fixed point. At a negative discount monotonicity
fails even for a point mass: 0≤1 but −1/2·0 > −1/2·1. The real-valued negative
example is intentionally outside the nonnegative discount API.

#469/#926 concern deterministic feasible plan summation and lifetime verification;
#511 exact Howard policy iteration and #512 stationary-weighted quadratic
contraction should share the evaluation core, not be imported here.
Reward-linearity/order for fixed rows and Green response residual weights are
natural separate clients; no weighted quadratic, occupancy, experiment
identification, or Green family is claimed by this leaf.

No CI, named axiom check, or independent replay is asserted for these new bytes.
A focused native build of the core and actual public umbrella test is required
before any change to reviewed refs or public design status.
