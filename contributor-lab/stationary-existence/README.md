# Stationary existence — gated integration packet (#464)

Status: fork-only candidate, not a production port, not an upstream PR, and not a certification of the changed file. Base: #582 head `2383de25e98cad47b021dc0ea3c12efb4ab275f7`. Do not move into MathEconLib/ until production scope and credit are agreed with Daniel Lyng as requested by Bo.

## Single theorem

```lean
theorem exists_stationary {S : Type*} [Fintype S] [Nonempty S]
    (P : S → FinDist S) :
    ∃ μ : FinDist S, FinDist.finMixture μ P = μ
```

Use the existing carrier, no new stationary predicate, no measurable-space assumptions. Proposed production placement: a separate leaf `MathEconLib/Probability/FinDist/StationaryExistence.lean` (name subject to review) importing `FinDist.Markov` and the needed topology/finite-sum lemmas. It must not import `FinDist.Kernel`; the measurable corollary is a client of the two independent leaves, not a dependency of finite existence. Only the main existence theorem should be public initially; helpers stay private. Reduce the broad experimental tactic import if the exact production check supports it.

## Proof architecture and transfer ledger

- Start from the uniform law (nonempty states) and use the existing ordinary function iteration `FinDist.Markov.iterStep`.
- Average the first n+1 laws in the simplex. Coordinatewise stationarity residual telescopes, bounded in absolute value by 1/(n+1).
- The continuous nonnegative L1 residual attains a minimum on the compact simplex. The averages have residual at most |S|/(n+1), so that minimum is zero. Each coordinate is then stationary.
- The [original comparator](https://github.com/Svyable/matheconlib/blob/b966a0a18a3f5a13c955274c9af698fb4daeb87f/contributor-lab/tau-ceti-comparator/Cesaro.lean) was independently verified on both pins ([matrix](https://github.com/Svyable/matheconlib/actions/runs/47960063965)). Its proof status does not transfer automatically to Candidate.lean: the iteration implementation and the average-step proof changed. No Econlib proof code was copied.
- [Bo's scope/credit condition](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7503308887) remains outstanding. Retain pinned Econlib provenance from [#464](https://github.com/matheconlib/matheconlib/issues/464) in any agreed production contribution; confirm preferred credit and participation before submission.

## Acceptance checks

1. After scope agreement and parent merges, refresh against current main; compile exact candidate with `lake env lean contributor-lab/stationary-existence/Candidate.lean` before promoting it. Check the named theorem's axioms (only propext, Classical.choice, Quot.sound permitted).
2. Move only the agreed proof to its own production leaf; regenerate umbrella imports; run lake build, lake lint, import checks and the proof-integrity checker. No new warning budget or changes to existing stability pins.
3. Reuse #497's employment regression (separation 1/10, job finding 2/5), not a third calibration. Apply the named existence theorem to obtain a law and use coordinate balance plus normalization to derive employment mass 4/5. Check the same law is invariant through the [separate follow-on bridge](https://github.com/Svyable/matheconlib/tree/finDist-stationary-invariance-followup) once both public leaves land.
4. Identity, deterministic flip, and absorbing transitions are boundary clients. Existence is unconditional on positivity, but identity shows uniqueness is not universal, and flip demonstrates that stationarity is not a convergence claim.
5. Strict positivity, Doeblin/Dobrushin, uniqueness, rate estimates, total-variation APIs, and ergodicity are outside this contribution. #480 remains an independent candidate.

Downstream architecture: finite stationary-policy Markov transitions for dynamic programming; joint laws, marginals and conditioning for persuasion; fixed-policy transition kernels for stochastic games; stationary distributions as one ingredient in equilibrium models. This does not establish optimal policies, equilibrium existence, or ergodicity in those models.

AI-assisted preparation; candidate is not yet compiled at this exact head.
