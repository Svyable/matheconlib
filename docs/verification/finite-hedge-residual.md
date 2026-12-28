# Markowitz × Black–Scholes (molecule 73) — finite hedge residual verification

## Immutable proof source

- Source commit: [`7654dcab13e3f415d63e9b9fa7f3c07a8e5a266e`](https://github.com/Svyable/matheconlib/tree/7654dcab13e3f415d63e9b9fa7f3c07a8e5a266e).
- Frozen base: [MathEconLib #758](https://github.com/matheconlib/matheconlib/pull/758), exact `55db224055a9dd1608de4977102263e1ff079729` (Bradford Cowgill/Raphael Coelho native claim-pricing stack; Apache-2.0). No edits to their branch.
- Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Source `MathEconLib/AssetMarket/HedgeResidual.lean`: Git blob `ea631cf89577686d83e6ef388812a5c42b056902`.
- Regression `MathEconLibTest/AssetMarket/HedgeResidual.lean`: Git blob `803b9f4a1236d022685cf9bc8bc91289e1362763`.
- Both immutable blobs matched the local `git hash-object` values before verification. Eight native dependency modules from the exact #758 pin were compiled; the original FinDist Basic contains pre-existing deprecation warnings.

## Passed checks

1. Both new modules compiled with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true` using isolated output and the exact shared package cache.
2. All 21 named declarations below were checked with an independent `#print axioms` file and exact-name/set verification; only `propext`, `Classical.choice`, and `Quot.sound`.
3. Separate official independent target-module replays against the pinned compiled imports were performed sequentially, each exit 0:
   - `leanchecker --verbose MathEconLib.AssetMarket.HedgeResidual`
   - `leanchecker --verbose MathEconLibTest.AssetMarket.HedgeResidual`
4. Independent exact rational arithmetic checked the fixture's squared-loss decomposition and variance minimum at 3,721 grid portfolios and 99 positive state-price witnesses for interior quotes. These checks supplement, not replace, the Lean theorem.

The independent replay is target-module replay, not a full fresh transitive dependency recheck. No hosted CI, upstream PR, or merger is asserted.

## Scope and sharp boundary

Using native Market delivery/cost and physical FinDist, orthogonality gives an exact squared-loss gap, and a unit cash holding adjusts the residual mean. If the unit cash delivery costs a nonzero amount, any specified hedge cost can coexist with the same residual variance. This is not a no-arbitrage statement. Zero loss under full physical support is exact replication; otherwise a claim quote is admissible precisely when the residual quote after subtracting hedge cost is admissible, using the existing #758 state-price criterion.

The finite incomplete three-state fixture uses equiprobable physical states, bond price/payoff 1, stock payoffs (0,1,2) at price 1/4, and claim (0,0,1). The least-squares hedge (cash −1/6, stock 1/2) gives residual (1/6,−1/3,1/6), variance 1/18, and cost −1/24. The actual admissible quote interval is (0,1/8), proved with explicit strictly positive state prices at every interior quote. In particular, the mean-square selected hedge cost is inadmissible under this fixture despite the original market satisfying no arbitrage. These are finite model results, not a continuous Black–Scholes formula, universal pricing prescription or financial advice.

## Named audit declarations

- `MathEconLib.AssetMarket.Market.hedgeLoss_gap_of_orthogonal`
- `MathEconLib.AssetMarket.Market.hedgeLoss_min_of_orthogonal`
- `MathEconLib.AssetMarket.Market.hedgeLoss_cash_adjust`
- `MathEconLib.AssetMarket.Market.hedgeVariance_min_of_orthogonal`
- `MathEconLib.AssetMarket.Market.hedgeVariance_cash_shift`
- `MathEconLib.AssetMarket.Market.exists_same_hedgeVariance_any_cost`
- `MathEconLib.AssetMarket.Market.hedgeLoss_zero_iff_delivery`
- `MathEconLib.AssetMarket.Market.noArbitrage_quote_of_zero_hedgeLoss`
- `MathEconLib.AssetMarket.Market.noArbitrage_quote_iff_residual`
- `MathEconLibTest.HedgeResidual.delivery_formula`
- `MathEconLibTest.HedgeResidual.cost_formula`
- `MathEconLibTest.HedgeResidual.cash_delivery`
- `MathEconLibTest.HedgeResidual.statePrice_iff`
- `MathEconLibTest.HedgeResidual.admissible_quote_iff`
- `MathEconLibTest.HedgeResidual.market_noArbitrage`
- `MathEconLibTest.HedgeResidual.residual_values`
- `MathEconLibTest.HedgeResidual.hedge_orthogonal`
- `MathEconLibTest.HedgeResidual.variance_minimum`
- `MathEconLibTest.HedgeResidual.variance_value`
- `MathEconLibTest.HedgeResidual.hedge_cost_not_admissible`
- `MathEconLibTest.HedgeResidual.any_cost_same_minimal_variance`
