# ID17 — report conditional moment feasibility (partial verification)

One joint finite information experiment must satisfy the given prior, report law and all report-conditional moment targets. Write nonnegative state/report masses x, impose both marginals and moment rows weighted by report mass. A report of zero mass imposes no restriction on a fictitious posterior. Native FinDist conditional law reconstructs one common kernel even at zero prior states. By Toda's finite algebraic Farkas lemma and native FiniteLP accounting, existence is equivalent to every signed row valuation nonnegative on every state-report column assigning a nonnegative bill to the targets. Failure has an attaining strict obstruction.

Concrete tests: two state indicators separately implementable under fair prior and report law using different kernels, but both cannot have mean one on the same positive-probability report. Explicit certificate gives price 1 to report zero and −1 to its two requested moment rows: each column has value ≥0 while target bill is −1/2. A null report target 999 is accepted, with valid positive-report moment 1/2. This is feasibility of finite information and moment specifications, not entropy-cost optimality, causal identification or estimation.

Scope checked #1215 linear target identification, #1357 supported coupling, #1245 rational inattention, distinct #12/#59/#85. Uses existing native APIs. Base #1361 at cc63a08afeee1a651b3767ba38ff1691dbdc8803 with unchanged #881 donor blob 973560bb6f1bbc63886c7376d244f4af2b13a517; exact LP blob a66d1623c69177d421745c5bafa07616261a746d. Lean 4.36.0, pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No new package dependencies or changes to native source.

## Verification status — not yet complete
- 3,419 focused native jobs succeeded; three inherited FinDist.Basic deprecation warnings and none in the new modules.
- Warning-fatal direct source, regression and importing audit passed.
- 23 named declarations (21 new, 2 donor) audited; all only propext, Classical.choice, Quot.sound. Seven production theorems + five definitions; five regression theorems + four definitions.
- Separate official target-module replays for Farkas, FiniteLP, and production module exited0 (sequential set-e script advanced to regression). Regression replay was started but executor disconnected/reconnected before final exit was observed. **Do not count as fully verified until final regression replay exit0.** Loaded pinned imports, not a fresh transitive closure replay.
- Independent exact table enumeration: 969 tables with total mass 16, 32,400 moment specifications, 387 jointly feasible, 427 each statistic separately feasible, 40 separately feasible but jointly infeasible, 12,960 null-report cases; no mismatch with balance equations.
- Source SHA256 9c8331e6c84019207e16f01a11c9d07b52ca50f24bc3a0857cf11b58666e03d4
- Test SHA256 d2fec73391db7036d17d74cb2275f18c0b965fe85845112a86241a9861b184d2
- Audit SHA256 5b2549f46e963aa268d45b36b8c1b5a3ba2a65f59746cc3f3b84a94339a5193d

AI-assisted formalization and verification. Held fork checkpoint; no hosted CI, upstream submission or main merge.
