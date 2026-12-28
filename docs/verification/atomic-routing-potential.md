# Nash × Rosenthal (molecule 68) — verification and donor provenance

## Exact proof source and provenance

- Source commit: [`9a9c0e8197f585c0e66a4ee294acf585be9839db`](https://github.com/Svyable/matheconlib/tree/9a9c0e8197f585c0e66a4ee294acf585be9839db).
- Base: MathEconLib upstream main `c4b8d5674cfe2186e4783210e0c020e6f38fd546`.
- Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Donor: Bolton Bailey's [MEL #274](https://github.com/matheconlib/matheconlib/pull/274), [immutable head `37946397c22f01ad0f57e870d05ea30121e7eb09`](https://github.com/BoltonBailey/matheconlib/tree/37946397c22f01ad0f57e870d05ea30121e7eb09), Apache-2.0 (donor LICENSE blob `8dada3edaf50dbc082c9a125058f25def75e625a`).
  - `Routing/Basic.lean`: byte-identical donor blob `d91b45a745d3a62bd2d47dc519fb2bcc4ac1628f`.
  - `Equilibrium/Population.lean`: original donor blob `58e489307713351b67a447a84b1636292fd9dccf`, adapted to current native EquilibriumProblem's player/state order, validity field, and equilibrium record; compatibility blob `25770f68b98842b403a851695465c9090d1aa115`. The file carries a prominent modification notice and original attribution. Population semantics unchanged.
- New source `MathEconLib/GameTheory/Routing/AtomicPotential.lean`: blob `5ca6c761113cb3f3ff8b8f5941632e8de93968c9`.
- New regression `MathEconLibTest/GameTheory/AtomicRoutingPotential.lean`: blob `f93fe836223b15ee6e6ea209a592de79ec8c308d`.

All four source/compatibility/test blobs were verified against local `git hash-object`. The older donor pins Lean 4.35.0; this held overlay tests its attributed source on the actual current 4.36 native interfaces. It is not a competing upstream implementation of #274.

## Verification

- Direct warning-fatal compilation passed for the two donor/compatibility files, both new files, and the required native StrategicGame.Basic and Equilibrium.Problem modules, using pinned package imports and isolated output. New and compatibility code checked with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true`.
- A programmatically checked exact-name audit of the following 20 declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
- Separate official independent target-module replays against pinned compiled imports both returned exit 0:
  - `leanchecker --verbose MathEconLib.GameTheory.Routing.AtomicPotential`
  - `leanchecker --verbose MathEconLibTest.GameTheory.AtomicRoutingPotential`
- No full fresh transitive replay or hosted CI is claimed. No upstream PR, publication, or merge.

- `MathEconLib.GameTheory.RoutingGame.affinePotential_nat_eq_sum`
- `MathEconLib.GameTheory.RoutingGame.affineAtomicPotential_eq_discrete`
- `MathEconLib.GameTheory.RoutingGame.load_add_flow`
- `MathEconLib.GameTheory.RoutingGame.load_unitMove`
- `MathEconLib.GameTheory.RoutingGame.affineAtomicPotential_add_two`
- `MathEconLib.GameTheory.RoutingGame.affineAtomicPotential_unitMove`
- `MathEconLib.GameTheory.RoutingGame.affineAtomicPotential_two_unitMoves`
- `MathEconLib.GameTheory.RoutingGame.profileFlow_update`
- `MathEconLib.GameTheory.RoutingGame.atomicGame_isNash_iff`
- `MathEconLib.GameTheory.RoutingGame.exists_atomicGame_isNash`
- `MathEconLibTest.AtomicRoutingPotential.binary_usage`
- `MathEconLibTest.AtomicRoutingPotential.affine_latency`
- `MathEconLibTest.AtomicRoutingPotential.route_load`
- `MathEconLibTest.AtomicRoutingPotential.route_latency`
- `MathEconLibTest.AtomicRoutingPotential.all_feasible`
- `MathEconLibTest.AtomicRoutingPotential.coordinated_accounting`
- `MathEconLibTest.AtomicRoutingPotential.coordination_falsifier`
- `MathEconLibTest.AtomicRoutingPotential.driverGame_exists_nash`
- `MathEconLibTest.AtomicRoutingPotential.initial_profile_flow`
- `MathEconLib.GameTheory.PopulationGame.isSubpopulationEquilibrium_iff`

## Mathematical scope

The affine discrete Rosenthal tariff equals the native load polynomial at nonnegative integer loads. Unit 0/1 path-usage moves price actual before/after own latency exactly. The mixed second difference adds the slope-weighted product of the two incremental edge-load vectors. The native StrategicGame carrier then gives the exact unilateral potential criterion and finite nonempty pure Nash existence.

The tested feasible two-driver instance has constant route latency 5/4 and alternative latency equal to its load. Each single move changes own latency by −1/4, while the joint potential changes by +1/2 and individual latency rises by 3/4. Thus simultaneous moves can reverse the sign inferred from unilateral incentives. No equivalence with nonatomic Wardrop equilibrium, improvement in social cost, arbitrary action-feasibility claim, or mathematical novelty claim is made.
