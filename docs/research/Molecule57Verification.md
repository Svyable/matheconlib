# Molecule 57: Myerson × Topkis posted-price comparative statics

Status: locally checked exact native Lean source (held branch only).

Native parent: upstream MEL `c4b8d5674cfe2186e4783210e0c020e6f38fd546`. Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Native imports are ValueDistribution.PostedPrice, ValueDistribution.StochasticDominance and ComparativeStatics.Topkis. The proof uses native sellerProfit, probAtLeast, ChoiceFunction.ofValue and StrongSetLE. This is monotonicity of posted-price choice (a particular deterministic single-parameter mechanism), not general auction-optimality.

## Mathematical result

For an ordered price grid, write demand in regime t as D_t(p), continuation value as v_t and acquisition charge as c_t. The native seller profit = v_t-c_t+(p-v_t)D_t(p). Its higher-vs-lower-price gain is exactly (q-v_t)D_t(q)-(p-v_t)D_t(p), independent of c_t. The theorem proves the precise equivalence between increasing differences and this gain being nondecreasing with the regime. For fixed v, the condition is precisely that (p-v) times the demand change increases with p; fixed-demand, rising continuation v automatically satisfies the condition by antitone demand.

The proof invokes MEL's native Topkis theorem, not a parallel choice notion. A finite nonempty menu attains both its least and greatest optimal prices. Both extrema rise when the cardinal condition holds and menus are strongly ordered, including ties. In a fixed menu no feasibility-crossing assumption is needed.

Native counterexample: equal masses at 1 and 3, then equal masses at 2 and 3. The latter stochastically dominates the former, so native demand is weakly higher at every price. Yet the unique global real optimal price falls from 3 to 2. The gain of price 3 versus price 2 flips from +1/2 to −1/2. Both discrete two-point revenue polygons (sale probabilities 0, 1/2, 1; revenue 0, 3/2, low value) have decreasing slopes, (3,−1) and (3,1); this is discrete polygon regularity, not a differentiable-density virtual-value statement. A separate concrete menu on prices 1 and 3 starts with both prices optimal at continuation −1, then only 3 at continuation zero.

Scope review: MEL #39 handles virtual-surplus sign conditions; #394 and #80 give uniform pricing comparative statics; #424 finite-grid approximation; #607 native Topkis theorem. This module supplies a general actual posted-price consumer and the atom-sensitive failure of FOSD-only monotonicity. No novelty or market-wide equilibrium claim.

## Verification receipt

```sh
lake build MathEconLibTest.ValueDistribution.PostedPriceMonotonicity
lake env lean -DwarningAsError=true MathEconLib/ValueDistribution/PostedPriceMonotonicity.lean
lake env lean -DwarningAsError=true MathEconLibTest/ValueDistribution/PostedPriceMonotonicity.lean
lake env lean -DwarningAsError=true docs/research/Molecule57Audit.lean
lake env leanchecker --verbose MathEconLib.ValueDistribution.PostedPriceMonotonicity MathEconLibTest.ValueDistribution.PostedPriceMonotonicity
```

- Exact local focused build (5,645 jobs): exit 0; both new modules warning-free.
- Both direct warning-fatal checks: exit 0.
- 26 named declarations audited (8 production theorems, 12 regression theorems, six definitions): only propext, Classical.choice, Quot.sound.
- Independent Lean kernel replay: both new modules, exit 0.
- No sorry, admit or custom axiom in the two new modules.
- Independent exact scaled-integer revenue grid: 1,015 two-atom paired distributions (a=0..6, b=a+1..8, c=a..8, d=max(b,c+1)..10; equal masses; coordinatewise larger higher regime). 100 strict reversals of unique optimal price, all 100 with decreasing slopes of the two discrete revenue polygons.
- Independent fixed-demand opportunity grid: prices (1,2,3), scaled integer demand 4≥d0≥d1≥d2≥0 and continuation v,w in -3..6 with v≤w. 1,925 comparisons, 518 with ties, no decrease of least or greatest maximizer.
- No hosted workflow run, external PR or upstream merge. These finite enumerations are corroboration, not proof or empirical frequencies.

SHA256 source: `0ae79a2dcab8875b085532eae35e74bc98a484b79c97ba6533cb3c849c1a0bf3`.
SHA256 regression: `ec5e59d782df9f807f936803b5b69f7a54de90ac6ce10d67e10da108ad67ab2d`.
SHA256 audit: `6ad232064c20cc6edbc54b1ed28d52a4af800298e6e65198a36375a11a6e8a24`.

AI-assisted development. Mathematical claims are restricted to checked declarations.
