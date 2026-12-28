# Molecule 12: exact Shannon loss under deterministic Blackwell pooling

Native parent: [MEL #1323](https://github.com/matheconlib/matheconlib/pull/1323), exact fork head `f7cb40485e763dd278ea14a83fc882bb0f1aa2fe`. The ChannelInformation source blob is `40b2e70b08fd904e89f69f30977d2166e2717783`. Native FinDist Basic, Expect, Map and WeightedSum are byte-identical at this parent and current upstream `c4b8d5674cfe2186e4783210e0c020e6f38fd546`. Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; Lean 4.36.0.

The deterministic garbling uses native FinDist.map. Strict convexity of the scalar Shannon function yields a nonnegative cell loss, the exact sum of such losses, and equality iff every fine report of positive marginal has the same Bayes posterior probabilities as its coarse report. Fine reports of zero marginal and states of zero prior mass impose no obligations. A positive fine marginal implies a positive coarse marginal, so both Bayes denominators are meaningful. Strict loss iff a state/report of positive support witnesses a differing likelihood ratio. The fair-bit regression attains a loss of exactly log(2) nats; a point prior yields zero loss.

This complements decision-specific value results in #676, #999 and #1042, robust funding #1365 and the #1323 information price theorem. #1245 has a rational-inattention KL chain rule and decision-cost monotonicity, not this deterministic posterior-preserving equality. No stochastic garbling converse, operational decision value claim, or mathematical-priority claim is made.

## Local verification (not hosted CI)

```sh
lake build MathEconLibTest.Decision.PoolingInformation
lake env lean -DwarningAsError=true MathEconLib/Decision/PoolingInformation.lean
lake env lean -DwarningAsError=true MathEconLibTest/Decision/PoolingInformation.lean
lake env lean -DwarningAsError=true docs/research/Molecule12Audit.lean
lake env leanchecker --verbose MathEconLib.Decision.PoolingInformation MathEconLibTest.Decision.PoolingInformation
```

- Focused build: 4,603 jobs, exit 0. Three existing FinDist.Basic deprecations; no warnings in the two new modules.
- Direct source and regression warning-fatal checks: exit 0.
- Named axiom checks: all 14 declarations use only propext, Classical.choice, Quot.sound.
- Independent leanchecker invocation: replayed both modules, exit 0.
- No sorry/admit/custom axioms in new source.
- Separate grid test: 3,200 finite two-state / three-fine-report / two-coarse-report channels including zero prior masses, 2,120 equality, 1,080 strict; exact rational posterior ratios and high-precision decimal information matched every case. This is a regression test, not a proof or empirical frequency.
- No hosted workflow, external PR, or merge invoked.

SHA256 source: `4c0fdcdf5ded5134be2b231219ce35c4dd20061d9438d7ff351b649c802c3849`.
SHA256 regression: `d632a43905c500b6d1be4f90e04a6f634a8f42baedc524c07d64db19129a80e5`.

AI-assisted proof development. The kernel, not this prose, establishes the stated theorem.
