# Verified: lossy earmarked development grants (molecule 50)

**Verified at exact source head `15526db7000e257dcca130c42b267482efe0b55a`.** All proof gates passed; the following records the immutable result and its scope. This receipt-only descendant changes no Lean or dependency file.

## Provenance

- Frozen own-branch base from MEL #1754, 14b14eeb9342650c1741f44567c519c5b65b49db, actual DevelopmentFinance module blob bde191c55d5a0cd900a95b91f6b3f48f10371b9f; its native Joint and Sponsor threshold API. #1758 at 5dd45b311635b045cb3504e82b33bf061e9717b0 derives welfare jumps under freely pooled appropriations.
- The existing unchanged BilateralBargaining module from #1717 (2ae29f77b original source, actual blob 163f272541ca36999fcd202f4e481629947acf5a) is added as an explicit exact source snapshot to this held branch because #1754 lacks it. It is not a new proof or reimplementation.
- Coase (1960), The Problem of Social Cost, DOI 10.1086/466560 (bilateral transfer accounting); Musgrave (1959), Theory of Public Finance (public budget context). No novelty claim.
- Existing #1348 and #1365 concern uncertain essential service budgets/common grants. Here the two programs have fixed independent cash thresholds and administrative interaccount transfers lose a fraction. One direction per transfer; no asymmetric information, dynamic budgets, or general public welfare theorem.

## Verified result

If initial earmark eA covers program A's minimum a, program B has minimum b and initial earmark eB, and transfers from A to B deliver fraction ηAB, then the least direct top-up to B is max(0,b-eB-ηAB(eA-a)). The opposite transfer direction cannot improve this feasibility test. The native pooled Joint budget is necessary if both delivery fractions are at most one, and agrees exactly at unit delivery. For two Sponsor programs of invoices 8 and 7 and domestic cutoff amounts 3 and 2, the grants each need 5. Earmarks (8,2) have enough pooled total, but half delivery needs a top-up exactly 1.5. A transfer of 3 attains that boundary.

## Verification receipt

- Exact focused run: [52411914868 / 162125788193](https://github.com/Svyable/matheconlib/actions/runs/52411914868/job/162125788193), conclusion success.
- Exact compiler: Lean 4.36.0, manifest blob `47274b816ae86aef78467135b2ccc291721d37e8`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Actual source blobs: `MathEconLibExamples/Choice/EarmarkedFinance.lean` = `2bdd1f215d8acd16e7f75022cec58881dbf360f8`; `MathEconLibTest/Choice/EarmarkedFinance.lean` = `4e2ede2e85be7a8be2d452cf0b50d6e364a9155e`. The original core is unchanged. The existing five examples were named public regression theorems rather than suppressing a private-module linter; their statements and models remain the same.
- In-run exact native donor identity checks passed: DevelopmentFinance `bde191c55d5a0cd900a95b91f6b3f48f10371b9f`; BilateralBargaining `163f272541ca36999fcd202f4e481629947acf5a`.
- Native focused build: 3,455 jobs, exit 0. Three pre-existing deprecation notices from the base FinDist.Basic dependency were observed; both new source and test files compiled separately with warnings fatal and no errors.
- 19 named declaration axiom audits passed, including all six public new theorems, the new definition, five donor theorems and seven named regression declarations. Only standard axioms permitted.
- Separate independent `lake env leanchecker --fresh --verbose MathEconLibExamples.Choice.EarmarkedFinance` and `lake env leanchecker --fresh --verbose MathEconLibTest.Choice.EarmarkedFinance` completed successfully. The logs report fresh replay of both target modules.
- No new upstream PR, main merge, registration or novelty claim. This is a held research result and not empirical budget advice.
