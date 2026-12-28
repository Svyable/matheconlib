# ID91 Coase × Shannon: complementary communication
**VERIFIED locally; held fork branch only.**

The native BilateralBargaining (#1717, fixed pin 2ae29f77b9d5fe6b71832a7d72e5749d55eb4e97) and FinDist.Expect APIs are used directly. Under the fair product binary prior, a separating deterministic one-way message admits a perfect parity decoder, whereas a nonseparating message has success probability exactly 1/2 for every decoder.

With correct-action benefit V ≥ 0 to the receiver, receiver verification fee cR, sender fee cS ≥ 0 and receiver-to-sender delivery fraction η ≥ 0, the exact voluntary implementation thresholds are

- weak participation: cR ≤ V/2 and cS ≤ η(V/2 − cR);
- strict participation: cR < V/2 and cS < η(V/2 − cR).

This explicitly preserves the option of reverse transfers in the native interface and proves that it cannot rescue a sender deficit. The intended physical transfer fraction is ≤1 (the theorem itself uses nonnegativity). For V=4, cR=0, cS=3/2, total gross gain is 1/2 but η=1/2 cannot implement the exchange; η=3/4 is exactly sufficient for weak participation, and strict participation fails. The test checks the actual payment 2 is individually rational at this boundary.

This is a truthful deterministic report, finite one-way coding example, not a general private-report incentive theorem or empirical claim. It is distinct from robust factor research complementarity #1660 and scientific discovery #1763; no novelty claim.

## Exact verification
- Candidate source at eca2e370 compiled unchanged after cache restoration: source Git blob d811a327b0bddb7f393b39255622eb4bb3c16438, SHA256 5d3497a337d0b8771433bd6e68161bdbef4cf1921efa62a74bd51b72779335f2.
- Regression source Git blob baa2cc27d42e4b1477f0ed9b7a0e5374eb53b35d; standalone published diagnostic audit moved out of the project test to avoid hash-command lint.
- Lean 4.36.0 and exact shared Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All eleven exact native MEL dependencies identified and byte-verified at #1717, compiled locally. [Dependency hashes](complementary-communication-dependencies.tsv).
- Original source and actual regression compiled with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true`, both exit 0. No proof-admission tokens.
- Standalone named audit compiled warning-fatal: all nine standard-only reports. [Audit source](complementary-communication-audit.lean.txt) · [actual reports](complementary-communication-axioms.log).
- Independent `leanchecker -v MathEconLibExamples.Competition.ComplementaryCommunication` exited 0. [Actual replay log](complementary-communication-replay.log).

No hosted CI, full native project check, upstream PR, main change, or merge. The source remains held for human review and any needed upstream API coordination.
