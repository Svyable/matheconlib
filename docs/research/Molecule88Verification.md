# ID88 — oracle covariate refinement and randomized-contrast precision

Draw a type from native FinDist then an independent fair treatment coin. Using native PotentialResponse, let Y1,Y0 be its potential outcomes. The fixed pretreatment group adjustment a gives 2Y1−a on treatment, −2Y0+a on control. Every adjustment is unbiased for the average effect. Its exact MSE about any target is the population effect's MSE plus E[(Y1+Y0−a)^2]. The conditional mean s=E[Y1+Y0 | group] minimizes the assignment-noise term, with an exact squared loss for any alternative adjustment. The proof uses native ConditionalExpect's event-weighted expectation identity (including null cells). With fine report g and deterministic coarsening k∘g, the coarse oracle contrast's excess MSE is the expectation of the squared difference of fine and coarse adjustments. It vanishes iff the two adjustments agree on every positive-mass type. At the population average effect this is exactly a variance comparison.

Checked example: equally likely baseline types 0 and 2, neither has any treatment effect. The pooled report's oracle adjustment is 2 and MSE is 4; the fine report's adjustments are 0 and 4 and MSE is zero. The same true effect therefore has radically different precision under covariate refinement. This is oracle precision under one sampled type and fair assignment and fixed adjustments. It does not claim that an oracle is known in practice, that same-sample estimates of adjustments are unbiased, or that fixed-count/cluster assignment behaves identically. No mathematical priority claim. Distinct from ID82 panel residual SSE and ID84 binary marginal partial identification. Scope searched Neyman stratification, Horvitz, covariate adjustment, stratification, and randomized variance, and checked native FinDist/PotentialResponse; #598 concerns staggered DiD, not this design. No duplicate matching theorem found.

Pinned current MEL main c4b8d5674cfe2186e4783210e0c020e6f38fd546, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No additional dependencies.

Verification (local only, no hosted CI):
- Focused native test build succeeded, 3411 jobs; three inherited FinDist.Basic deprecation warnings, no new-module warnings.
- Both exact production and regression files passed direct `lake env lean -DwarningAsError=true`.
- Importing Molecule88Audit passed warning-fatal; 17 named declarations all standard-only (propext, Classical.choice, Quot.sound). 8 production theorems + 3 definitions, 4 regression theorems + 2 definitions.
- Separate sequential official `lake env leanchecker --verbose` target-module replays passed exit0 for both source and test. Pinned imports loaded; not a fresh transitive closure replay.
- Exact independent rational enumeration: 10,935 three-type systems with all potential outcomes −1,0,1 and probability weights summing to one in quarters; 8,748 with a zero-weight type, 5,629 zero precision gaps and 5,306 positive gaps. Three alternative fine adjustments checked per system (32,805); no discrepancies in unbiasedness, loss decomposition or support criterion.
- Source SHA256 c62c4a3796bb037544e51f3b997a9eb5ca62e5ec622bcb05ea034917fca404ad
- Test SHA256 1dad3baf71478af316349d9b51ad86062da2851a2c28d12ee5cbc68beb9ff2da
- Audit SHA256 2ce3ea652f8363f9a0db127572b4090e274ec03cd5c5cde8851670ebf7074a4d

AI-assisted Lean formalization and verification. Held fork source; no external PR, merge, or empirical precision claim.
