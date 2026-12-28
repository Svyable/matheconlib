# Nash payoff perturbation — verification receipt (molecule 69)

## Immutable proof source

- Source commit: [`27b41b4eda191e0c6f6881b552ba14fb3ef94216`](https://github.com/Svyable/matheconlib/tree/27b41b4eda191e0c6f6881b552ba14fb3ef94216).
- Base: MathEconLib main `c4b8d5674cfe2186e4783210e0c020e6f38fd546`.
- Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Source: `MathEconLib/GameTheory/Strategic/PayoffPerturbation.lean`, Git blob `ce7519e7ba53fbaabab7bd26e3e141ff2a91140f`.
- Regression: `MathEconLibTest/GameTheory/PayoffPerturbation.lean`, Git blob `46c5b6ee4ba6688deb52b9c0e44f6bb9746d27cc`.

Both local source blobs were compared using `git hash-object` with the immutable GitHub blobs. The 28 recursively needed native MathEconLib modules, including Schauder, Kakutani, and strategic-game existence, were compiled from this exact base. Existing upstream dependency deprecation warnings were not represented as new warnings.

## Passed gates

1. Direct compilation of both new modules, using the pinned Mathlib cache and isolated output, exited 0 with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true`.
2. An independent audit file generated `#print axioms` for the 14 declarations below. Every row contained only `propext`, `Classical.choice`, and `Quot.sound`; a programmatic exact-name/set check passed.
3. Separate official independent target-module replays against the loaded pinned imports, run sequentially, both exited 0:
   - `leanchecker --verbose MathEconLib.GameTheory.Strategic.PayoffPerturbation`
   - `leanchecker --verbose MathEconLibTest.GameTheory.PayoffPerturbation`

**Replay scope:** these are independent target-module checks, not a fresh recheck of every imported theorem. A separate `leanchecker --fresh MathEconLibTest.GameTheory.PayoffPerturbation` transitive-closure attempt was intentionally interrupted after about 25 minutes without a terminal result; exit 130. No full fresh-transitive success or hosted CI result is claimed.

## Audited declarations

In `MathEconLib.GameTheory.StrategicGame`:

- `nashWithin_iff`
- `nashWithin_zero_iff`
- `nashWithin_of_errorBand`
- `nashWithin_of_abs_error`
- `finiteMixed_errorBand`
- `finiteMixed_nashWithin_of_errorBand`
- `finiteMixed_nashWithin_of_abs_error`
- `exists_nominal_mixedNash_with_actual_band`
- `exists_nominal_mixedNash_with_actual_abs`

In `MathEconLibTest.PayoffPerturbation`:

- `error_radius`
- `nominal_pure`
- `sharp_pure`
- `nominal_mixed`
- `sharp_mixed`

## Scope

Native approximate unilateral deviation comparisons, with playerwise payoff-error band width (u_i-l_i), and its absolute-radius specialization. Finite independent mixed strategies retain the band, and actual native finite mixed Nash existence supplies a nominal equilibrium with the certified actual deviation bound. The two-action controls attain the uniform tolerance (arepsilon+2delta) in pure and mixed actions. No general strategy-distance stability or novelty claim. This branch is held for review; no upstream submission or merger was performed.
