# Candidate only: lossy earmarked development grants (molecule 50)

**UNVERIFIED. Do not count this as a theorem or certified molecule.** The cloud workspace reset, removing the local Lean 4.36/Mathlib cache. No compiler run, axiom audit, replay or hosted CI has been performed for these new files. The following proof scripts are proposed, not certified.

## Provenance

- Frozen own-branch base from MEL #1754, 14b14eeb9342650c1741f44567c519c5b65b49db, actual DevelopmentFinance module blob bde191c55d5a0cd900a95b91f6b3f48f10371b9f; its native Joint and Sponsor threshold API. #1758 at 5dd45b311635b045cb3504e82b33bf061e9717b0 derives welfare jumps under freely pooled appropriations.
- The existing unchanged BilateralBargaining module from #1717 (2ae29f77b original source, actual blob 163f272541ca36999fcd202f4e481629947acf5a) is added as an explicit exact source snapshot to this held branch because #1754 lacks it. It is not a new proof or reimplementation.
- Coase (1960), The Problem of Social Cost, DOI 10.1086/466560 (bilateral transfer accounting); Musgrave (1959), Theory of Public Finance (public budget context). No novelty claim.
- Existing #1348 and #1365 concern uncertain essential service budgets/common grants. Here the two programs have fixed independent cash thresholds and administrative interaccount transfers lose a fraction. One direction per transfer; no asymmetric information, dynamic budgets, or general public welfare theorem.

## Intended result

If initial earmark eA covers program A's minimum a, program B has minimum b and initial earmark eB, and transfers from A to B deliver fraction ηAB, then the least direct top-up to B is max(0,b-eB-ηAB(eA-a)). The opposite transfer direction cannot improve this feasibility test. The native pooled Joint budget is necessary if both delivery fractions are at most one, and agrees exactly at unit delivery. For two Sponsor programs of invoices 8 and 7 and domestic cutoff amounts 3 and 2, the grants each need 5. Earmarks (8,2) have enough pooled total, but half delivery needs a top-up exactly 1.5. A transfer of 3 attains that boundary.

## Required verification after cache recovery

Compile actual source and test modules with warning-as-error on frozen Lean 4.36.0 / manifest Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, inspect native direct imports and proof-linter output, run the named axiom file (only propext, Classical.choice, Quot.sound permitted), run independent leanchecker on the new source module. Refetch exact final committed blobs, update this receipt with actual logs, and only then count the molecule. No workflow dispatch or upstream submission.
