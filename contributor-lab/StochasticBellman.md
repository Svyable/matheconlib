# Stochastic Bellman certificates

[Lean source](StochasticBellman.lean) · [action comparison in the deterministic model](https://github.com/matheconlib/matheconlib/pull/614)

**Decision.** A productive asset pays 1 if kept and survives with probability ½.
Harvesting pays 3/2 once. Exhaustion is absorbing. Starting productive, keeping
forever is optimal for discounts from 2/3 up to 1 in the Bellman sense below.
At the cutoff the two actions tie. Below the cutoff the stationary keep rule
cannot satisfy the optimality equations. Even at discount one its loss against
a planner who can change actions every period is at most 3 over any horizon.
See `asset_cutoff`.

## What a solver can check

Use finite states, finite nonempty feasible menus, real rewards and FinDist
transition rows. Write Qβ(v,s,a) for reward plus β times expected continuation,
Tβ for the feasible maximum, and Gβ for an ordered difference of two Qβ scores.
Write τ for the total variation between the two rows in this comparison, with
TV defined as half their L1 distance. Let k bound TV between any feasible rows
in **distinct** states. Write sp(f) for max f minus min f.

1. For a single discount β < 1, `sharp_tv` bounds the absolute gap error by
   βτ sp(v − Tβv)/(1 − βk). Taking k = 1 recovers the unmixed result. The
   numerator can vanish even when the value errors are large. `sharp_family`
   attains equality with two states, survival probabilities k and q in [0,k],
   zero rewards and a unit high-state approximation. Thus τ = k − q and the
   true gap vanishes. The example covers every 0 ≤ τ ≤ k ≤ 1.
2. `local_span` lets the user replace a global mixing constant by local
   inequalities with each rival's actual slack. `margins_iff` characterizes
   simultaneous lower bounds on all ordered gaps by a signed table on pairs
   of states. Its verification side uses only the supplied table and model.
   The completeness proof uses the exact value to construct a witness. It does
   not promise a shortcut for finding that witness.
3. For an interval [l,1], choose **one** continuation table v and k < 1.
   At just t = l and t = 1 check, for each action comparison,

       τ sp(v − t T₁v) ≤ (1 − tk)(G₁(v,s,a,b) − m).

   After writing the span as a family of pairwise inequalities, each test is
   affine in t. `interval_certificate` gives margin m for the whole interval.
   At t = 1 the solution means T₁w = w + g. `bias_exists` constructs it via
   contraction of an iterate of the anchored map, without a common atom
   assumption. No claim is made that the undiscounted reward sum converges.
4. `uniform_policy` applies the endpoint checks with m = 0 to every feasible
   rival of a stationary rule π. For zero terminal reward its loss against the
   optimal n-step Bellman recursion is at most βⁿ R/(1 − βk), where R bounds
   the span of maximal immediate rewards. This includes β = 1, so the
   per-period regret is at most R/[n(1 − k)] there for n > 0.

## Reproduction

From the fork branch root with the pinned toolchain, run

```sh
lake exe cache get
lake build MathEconLib.DynamicProgramming.Bellman MathEconLib.Probability.FinDist.Expect
lake env lean -DwarningAsError=true contributor-lab/StochasticBellman.lean
```

The independent integer check in [check_stochastic_bellman.py](check_stochastic_bellman.py)
enumerates all two-state, two-action models on its grid. Of 275,562 comparisons,
21,836 attain the bound with positive error. Mixing certifies 9,728 additional
decisions compared with using the same action TV and setting k = 1.

The focused workflow checks the checked-out SHA, rejects proof placeholders,
and audits the printed dependencies of all named public theorems. This is a
research development using the existing FinDist API. It introduces a local
model while the upstream stochastic interface is under discussion. It makes
no claim of mathematical priority.
