# Molecule 7: Shapley × Edmonds

**Scope.** Native Edmonds upper-bound bases and actual random-order marginal pay, no new Shapley implementation. The held branch is a child of MEL [#1606](https://github.com/matheconlib/matheconlib/pull/1606) at `81d0ba606a8eb6dc0f27e5e61bd74259f04ff15e`. Its Edmonds source blob `2e2953fe6fd030167f344083e8a4e2c8c37d32d2` equals the held [#308](https://github.com/Svyable/matheconlib/pull/308) file. The existing example [#1299](https://github.com/matheconlib/matheconlib/pull/1299) at `e9fcd3a825786890bdbfab2bf019223f2dcb8623` is staged unchanged in a separate donor commit (MarginalOrders source blob `c156c05fb13f6c3835145a9578eaf777e7746282`). FinDist Basic, Expect, WeightedSum, toolchain and Mathlib lock are identical between both parents. No umbrella or core API changes. The adapter is in Examples to avoid a core-library dependency on a worked example.

## Results

Let f be normalized submodular, r participant-to-rank and e=r inverse, a finite enumeration. For each participant i, its native MarginalOrders.pay is exactly the native Edmonds.greedy increment. Each such permutation marginal belongs to Edmonds.base. This base is the upper-coalition-bound set; efficiency means total f(univ). The convex-game core is oriented oppositely: the negative allocation belongs to the lower-bound core of the negative function. The sign equivalence is explicit.

For any native FinDist over orders, the expected marginal lies in the base, by applying #1299's actual supermodular lottery theorem to the negative function. Uniform is the random-order Shapley definition, without claiming a factorial formula equivalence.

The stronger result retains native Edmonds.loss: the cost of averaging random orders at fixed sorted prices is the sum of strict price-gap terms times expected unused prefix capacity. The mean maximizes native linear surplus **iff every order of positive probability is itself a maximizing permutation marginal**. Zero-mass orders impose no condition.

Three checked regressions:
- Unit additive capacity pays one unit to every participant for every order and lottery.
- Two complementary players (grand coalition capacity 1, singleton capacities 0) make the base empty: the mean cannot meet both upper bounds and efficiency. Normalization is retained; submodularity fails.
- For submodular unit-rank capacity, uniform random-order Shapley is feasible but is not a maximizer for every signed linear objective: give positive reward only to the second arrival of one positive-probability order; that order loses the unit while the swapped order receives it. The new iff proves the failure.

This is a classical finite bridge and an exact certificate, not a mathematical priority or general social-welfare claim. Related existing #1299 concerns lower bounds in convex games; #308/#1606 give greedy bases and support, not the typed permutation compatibility or expected-slack certificate. No overlap found with the separate cost-sharing and discovery work.

## Local verification

Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake build MathEconLibTest.Optimization.EdmondsMarginalOrders
lake env lean -DwarningAsError=true MathEconLibExamples/GameTheory/EdmondsMarginalOrders.lean
lake env lean -DwarningAsError=true MathEconLibTest/Optimization/EdmondsMarginalOrders.lean
lake env lean -DwarningAsError=true docs/research/Molecule07Audit.lean
lake env leanchecker --verbose MathEconLibExamples.GameTheory.EdmondsMarginalOrders MathEconLibTest.Optimization.EdmondsMarginalOrders MathEconLib.Optimization.Edmonds MathEconLibExamples.GameTheory.MarginalOrders
```

- Focused native build 3,421 jobs, exit 0. No warnings in the new modules; three pre-existing FinDist.Basic deprecations.
- Both direct warning-fatal source checks exit 0.
- 29 new named declarations (13 bridge theorems, 12 regression theorems, four definitions), and two donor endpoints (31 named audits total): standard axioms only.
- Initial combined four-module replay was killed by resource pressure (exit 137, not counted). The sequential retry ran a separate leanchecker process per module, independently replaying both new modules and both native donors with exit 0.
- No sorry/admit/custom axiom in the new source.
- Independent exact integer-scaled corroboration: all 4^7 normalized three-player coalition tables with nonempty values in {-1,0,1,2} filtered to 1,390 submodular capacities; 8,340 actual order marginals, 2,780 mean base feasibility checks (uniform and lottery weights 1,2,3,0,1,2), and 37,530 signed-weight objective comparisons (prices {-1,0,1}) against maximum permutation values and support-optimality criterion, including 5,922 optimal weighted means. Zero discrepancies. This is not an empirical frequency or replacement for proof.
- No hosted CI triggered; no external PR, upstream merge, or main change.

Source SHA256 `707c2bb30b2b5fa88f6a0433d7e9c3463479b2fae5f63fee3bd567a9b0f7cc47`.
Regression SHA256 `9a90c5ed3236a0e2a276b5a9b40f35ec7380885cd09a381efa198349893a9d25`.
Unchanged MarginalOrders donor SHA256 `13833054fb71a3d1d97fbf7493a276443e27a1d9787dd8a923a8aa29dcba9e6b`.
Audit SHA256 `6d1237dcfa2f29221a202b145e34e4a28e9dbdb9cbd78a48ed170b66c53f70e5`.

AI-assisted proof implementation. Kernel checks establish the statements, not this report.
