# When to pay for a second report

One unknown joint law is selected before either report is seen. A policy starts with report A and may buy binary report B after either A outcome. The signed payoff table is (x, a−x, b−x, t−a−b+x); the admissible law is represented by x ∈ [lo,hi]. Branch fees c0,c1 are the quoted fee multiplied by branch probabilities in exact payoff units; the theorem permits any nonnegative branch fees. The payoffs use an integer grid (rational units may be rescaled); this file does not claim a real-valued API theorem.

The A-only baseline is max(0,a)+max(0,t−a). The two row no-purchase intervals are [min(0,a)−c0,max(0,a)+c0] and [b−max(0,t−a)−c1,b−min(0,t−a)+c1]. At a fixed x each row's incremental value is its distance to its interval. Clip both intervals to [lo,hi]. The exact commitment premium **over separately reoptimized branches** is the gap between the clipped intervals. A pure committed plan attains it; a common feasible x bounds every pure plan and every rational mixture. If the intervals overlap there is no premium. If they separate, the two active affine gains have opposite slopes and add to a constant.

* **Selective purchase reversal:** the same two reports and fee 5 give a worst-case payoff of −1 if bought up front; buying only after A=0 gives +1. Neither signal alone helps. The two state tables have total 20, A marginal 4, B marginal 10, and state-specific top-left-cell restrictions that give the exact signed range [2,4]. Lean checks the feasible image and the selective optimum; the up-front value is 2·2−5 since the signed table is (+x,−x,−x,+x).
* **Commitment reversal:** both branches strictly prefer to skip if each may choose its own worst case, yet the jointly committed plan guarantees +2. The signed interval [1,5] and row fees 2,3 give disjoint clipped intervals [1,2] and [4,5]. Lean checks the feasible image, local strict choices, and the joint optimum.

`signed_table_saddle` includes all six row decisions (stop and take either action, or buy and respond to either/both/neither outcome). `randomized_upper` covers finite mixtures with a common denominator. `own_guarantee` and `own_upper` give the separate-branch value. Branches do not get to reset which joint law was chosen.

This is separate from [fork #109](https://github.com/Svyable/matheconlib/pull/109), which prices an up-front joint observation. Related: [de Oliveira, Ishii, Lin](https://doi.org/10.1093/restud/rdag117) on robust information aggregation, [Levy–Razin](https://doi.org/10.1016/j.jet.2020.105075) on bounded-dependence interim aggregation, and [Epstein–Schneider](https://doi.org/10.1016/S0022-0531(03)00097-8) on the broader link between rectangularity and dynamic consistency. The contribution here is the explicit sharp interval formula and feasible reversals, not priority for that general link.

Replay with Lean 4.36.0:
```sh
lean -DwarningAsError=true -o SelectiveReport.olean SelectiveReport.lean
LEAN_PATH=. leanchecker SelectiveReport
```
