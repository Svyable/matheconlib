# The price of a second binary report

Suppose a buyer must choose whether to act, and has two binary reports. The buyer knows each report's conditional marginal distribution. Unlike full correlation ambiguity, they can also bound the joint report probability separately in the gain and loss states. What is the largest fee the buyer can justify for access to both reports instead of the better single report?

**Answer (fixed-point model):** Let the signed gains in four cells be `x, a-x, b-x, t-a-b+x`. Let `J(x)` be the sum of their positive parts, and `C = max(0,t,a,t-a,b,t-b)` the best single-report payoff (including no information). Pick the explicit reference `z` constructed in Lean with `J(z)=C`; it need not be a feasible law. If `[L,H]` is the feasible interval of `x`, the exact premium is
`J(max(L,min(H,z))) - C`.
Pay strictly less than this premium, and decline strictly more. A pure decision rule attains the guarantee; rational randomization cannot improve it.

Why clipping works: if the reference is inside the interval, a single-report rule attains the upper bound. Otherwise, use the best joint rule at the nearer endpoint. Its gain is affine in the unknown coordinate, and comparison to the reference proves that it improves in the direction into the interval. This both identifies a least-favorable table and yields one implementable rule, not an oracle that needs to know the true dependence.

## Input example

Take 12 gain-state units and 12 loss-state units. Each report has marginal 6 in both states, and gains/losses have already been scaled to the same payoff mass units. If the gain-state joint cell lies in [4,5] and the loss-state joint cell lies in [0,1], the signed interval is [3,5]. The buyer takes the action on agreement and the robust gain is 6; the price 5 pays, 6 breaks even. If all one knows is that each state's joint cell is in [0,5], the signed interval is [-5,5] and the premium drops to zero. No single-report statistic distinguishes the two cases. For probability inputs in this example divide all values and the fee by 24.

## Scope and prior work

- This proves the interval result for exact integer payoff units (rational payoff-mass data may be scaled, with the interval quantification in Lean still on the fixed-point grid). The proof uses no stochastic independence or prior estimate for the unknown dependence. The model is ex ante: the buyer commits to a rule before nature selects the joint law and before reports are realized.
- [de Oliveira, Ishii and Lin, Theorem 1](https://doi.org/10.1093/restud/rdag117) proves best-source optimality with unrestricted dependence uncertainty in the two-state, two-action setting. That baseline is not new. [Levy and Razin](https://doi.org/10.1016/j.jet.2020.105075) study bounded dependence from the interim forecast-aggregation perspective. This contribution isolates the exact ex-ante fee and an implementable optimal rule for independent statewise joint-cell intervals. No priority claim is made.
- `cell_feasible_iff` clips each supplied statewise interval to physically feasible table entries. `difference_image` shows every gridpoint in the projected interval has an admissible pair of state tables, not just that all admissible pairs lie in the interval.
- `interval_saddle`, `fee_test`, `mixed_upper`, and `statewise_fee_test` are entry points. Standalone research; no umbrella import, real-valued interface, or upstream change in this draft.

```sh
lean -DwarningAsError=true -o DependencePremium.olean DependencePremium.lean
LEAN_PATH=. leanchecker DependencePremium
```
