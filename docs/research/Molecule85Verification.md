# ID85 — verified propensity pooling and standardization

Sample a finite population type, then assign a Bernoulli treatment conditional on that type. Use native PotentialResponse, FinDist.finMixture/map, and ConditionalExpect to define the actual observed-arm contrast. With e the type-dependent propensity and q=E[e] strictly between zero and one, its exact bias relative to the average potential effect is Cov(e,Y1)/q + Cov(e,Y0)/(1-q). Cellwise constant propensity on positive support implies no bias. Population-weighted fine-cell standardization recovers the average potential effect when propensity is determined by the fine report and both arms have positive propensity in every cell; null cells have zero weight. Fully pooling these reports preserves the standardized contrast iff the two bias terms sum to zero. The same within-cell bias identity applies to any coarse-cell posterior. This is not a generic DAG theorem or inference guarantee, and numerical reversal requires the modeled assignment and overlap assumptions. No priority claim.

Verified two-stratum example: equal population shares, baselines 0 and 10, individual treatment effect +1 in both strata, propensities 3/4 and 1/4. Actual pooled treated and control means are respectively 7/2 and 15/2; pooled contrast is -4, whereas fine standardization is +1. This shows pooling can reverse the sign even under correct fine adjustment.

Base native MEL main c4b8d5674cfe2186e4783210e0c020e6f38fd546, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Scope search found no matching native Simpson/backdoor/ignorability/stratification PR. Distinct from ID84 binary benefit partial identification and ID88 randomized oracle precision. No new dependencies.

## Verification
- Supersedes explicitly unverified checkpoint 30c71c4946a4dec18f48d217dd202a7378e07742 after restored shared executor and exact replay.
- Focused native test build completed 3,411 jobs. Three inherited deprecation warnings in FinDist.Basic; no warnings in either new module.
- Both exact new modules and importing Molecule85Audit passed direct `lake env lean -DwarningAsError=true`.
- 23 public named declarations audited (14 production, 9 regression; 10 production theorems, 4 definitions; 6 regression theorems, 3 definitions). All only propext, Classical.choice, Quot.sound.
- Separate sequential official `lake env leanchecker --verbose` target-module replays passed exit0 for both source and test. This checks the modules against pinned loaded imports, not a fresh transitive replay.
- Independent exact Fraction enumeration: 295,245 three-type systems (weights in quarters, propensities 1/4,1/2,3/4; all potential outcomes -1,0,1); 141,801 unbiased pooling cases, 5,472 sign reversals, 236,196 cases with a null type; no disagreement with bias identity, cancellation criterion or fine standardization.
- Source SHA256 6873344a9fd1b18a4c036827345badf436015933f6aa2bab17bedba273c957b5
- Test SHA256 d80220219f828f79c01ad8298351eaacf7691779f02871c979bf2b7f4918a74b
- Audit SHA256 8cab9883f2ec657b5cade09316c07abc7e259cf8dd0ea097d8290232f52bcea9

AI-assisted formalization and independent verification. Held fork source only; no upstream submission, hosted CI or main merge.
