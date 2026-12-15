# Tau Ceti / MathEconLib: pilot evidence and decision record

7 December 2026 · [upstream exploration #490](https://github.com/matheconlib/matheconlib/issues/490) · isolated fork only.

## Verified result

At the immutable [proof + regression commit 708b0cb](https://github.com/Svyable/matheconlib/tree/708b0cb19f545b732c4227b9f782aa05c0f6261a/contributor-lab/tau-ceti), Lean proves:

```lean
theorem exists_stationary {S : Type*} [Fintype S] [Nonempty S]
    (P : S → FinDist S) :
    ∃ μ : FinDist S, FinDist.finMixture μ P = μ
```

The proof uses the existing FinDist simplex, the coordinate expression for finite mixtures and Tau Ceti's Schauder fixed-point theorem. No additional probability carrier, irreducibility or positivity assumptions. All five named economic/boundary regressions and the existence theorem compiled; each has exactly the transitive axiom set {propext, Classical.choice, Quot.sound}. The two-state employment example has stationary mass 4/5 on employment; the identity leaves every law unchanged; the flip has a stationary uniform law and exchanges the two point masses. The last two examples distinguish existence from uniqueness and convergence. This is not a formal theorem of nonconvergence or a full-library proof-integrity audit.

Evidence: [successful job](https://github.com/Svyable/matheconlib/actions/runs/47932021297/job/147022659964), [artifact](https://github.com/Svyable/matheconlib/actions/runs/47932021297/artifacts/16110961480) (expires 21 December 2026). The earlier successful [run 47823765706](https://github.com/Svyable/matheconlib/actions/runs/47823765706) tested existence before regressions.

## Reproducible inputs

- Lean: leanprover/lean4:v4.36.0
- MathEconLib: [7da15469f06d4bfd847a1713cdab75c82b488118](https://github.com/matheconlib/matheconlib/commit/7da15469f06d4bfd847a1713cdab75c82b488118), the tested head of upgrade PR #357, not an assumption that it has merged.
- Tau Ceti: [d91980bdc255e6e50506be147ad9bcb88eb9fcc0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0), resolved tag v4.36.0.
- Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All nine shared package revisions match, checked against the resolved manifest.
- Source theorem: [TauCeti.schauderFixedPoint_compactConvex](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Convex/SchauderFixedPoint.lean). Apache-2.0; Tau Ceti contributors credited. MathEconLib FinDist reused as-is.

Run the fork's [combined workflow](https://github.com/Svyable/matheconlib/blob/708b0cb19f545b732c4227b9f782aa05c0f6261a/.github/workflows/tau-ceti-pilot.yml) on ubuntu-24.04. The workflow creates a temporary downstream Lake project, verifies all manifest pins, uses Mathlib's cache, builds only the actual FinDist and Schauder leaves, elaborates Pilot.lean and checks six named axiom reports. It captures manifests/logs/size measurements and repeats the targeted build warm. No production pins are changed. Installer and action tags are not immutable; recorded mathematical source revisions are.

## Measurement record (seconds)

| Run | FinDist leaf | Additional Schauder leaf | Lean proof file | Warm targeted build |
|---|---:|---:|---:|---:|
| 47818501050 | 2.925 | 179.314 | failed | skipped |
| 47823765706 | 2.641 | 139.628 | 2.480 (existence only) | 1.988 |
| 47932021297 | 3.342 | 230.292 | 3.759 (with examples) | 2.441 |
| 47932343609 (no Tau Ceti) | 2.278 | N/A | failed after 2.373 | skipped |
| 47956607157 (no Tau Ceti) | 2.203 | N/A | 2.263 (existence only) | 1.110 |

These are observed sequential targeted build times with Mathlib cached and Tau Ceti built from source. Not a full-library benchmark or controlled repeated paired comparison. Lake reported 3373 jobs for the baseline leaf and 7283 for Schauder; these are build job counts, not declaration or module counts. Do not interpret the timing difference as a universal slowdown or infer cache savings without measurement. Five simplex deprecation warnings remain on the tested old FinDist representation; do not migrate it in this experiment.

## Comparator and placement recommendation

[Cesaro.lean](https://github.com/Svyable/matheconlib/blob/b966a0a18a3f5a13c955274c9af698fb4daeb87f/contributor-lab/tau-ceti-comparator/Cesaro.lean) uses the identical mathematical statement, finite Cesaro averages and minimization of an L1 residual on the compact simplex. Its [first run](https://github.com/Svyable/matheconlib/actions/runs/47932343609) verified the independent manifest contains no Tau Ceti, but elaboration failed at an unspecialized telescoping rewrite. The repair explicitly instantiates the function and index; [rerun](https://github.com/Svyable/matheconlib/actions/runs/47956607157/job/147108044888) passed all stages, verifying the absence of a Tau Ceti dependency and the exact named theorem axiom set {propext, Classical.choice, Quot.sound}. [Evidence artifact](https://github.com/Svyable/matheconlib/actions/runs/47956607157/artifacts/16121872061) expires 22 December 2026. Warm proof elaboration: 2.168s. The comparator uses more local proof helpers, but eliminates the additional Tau Ceti build closure. Keep the comparator in its [separate workflow](https://github.com/Svyable/matheconlib/blob/e4d8f911d8b49d7d36a3da415df1c277bb58997c/.github/workflows/tau-ceti-comparator.yml).

Recommendation: prefer the verified narrower existing-library Cesaro route for #464. Tau Ceti's general fixed-point theorem has clear reuse value but the isolated import has measurable cold build cost; preserve it as a viable downstream research dependency. Revisit a core dependency only for demonstrated recurring fixed-point consumers. Bo's direction in #464 and #492 is to make finite stationarity a checked specialization of Mathlib's Kernel.Invariant using the PMF/kernel bridges, not a second public carrier. The v4.36.0 pilot does not verify the current v4.35.0 production port; the latter requires fresh CI and normal coordination. Both routes are experiments, not a competing implementation or assignment. Consult #464 maintainers and Daniel Lyng before any production contribution.

## Transferable integration protocol

For the next candidate: (1) state the exact downstream consumer and canonical carrier; (2) check existing Mathlib/MathEconLib declarations first; (3) pin and inspect the precise external theorem, including assumptions and credit; (4) match all dependency commits; (5) compile actual leaf imports and one nontrivial economic client; (6) test boundaries and named transitive axioms; (7) compare a credible dependency-free alternative and record actual costs; (8) decide discovery-only, downstream, narrow adaptation/upstream request, or separate core dependency proposal. Preserve failed runs as evidence, never weaken statements to get green CI.

Next mathematical candidates: general correspondence fixed points (Kakutani) and linear-programming duality only when compatible source pins are identified, because the specific later source paths in #490 were absent at the tested stable tag. Prioritize unique multi-consumer capabilities rather than a broad import. TauCetiReview rubric inspection is complete but an independent engine replay is not; tooling remains a separate decision. No automatic worker deployment or governance changes.

AI-assisted research and implementation. All verified claims above are backed by specified CI jobs; future plans are not verified.
