# ID84 — binary response partial identification

This is the binary Fréchet coupling specialization of the causal response API, not a new transport solver. On the actual native `PotentialResponse` and `FinDist.map`, success probability p under control and q under treatment identify only net benefit q-p. Individual beneficiary mass t can be any real point in [max(0,q-p), min(q,1-p)]. Each attainable table has cells (1-p-t, t, p-q+t, q-t). The squared effect second moment is 2t-(q-p). Equal fair marginals allow zero versus one-half individual beneficiaries and zero versus unit squared effect; both full arm laws coincide. This is population-law partial identification, not sampling inference, randomization proof, general-outcome optimal transport, or causal estimation. No mathematical priority claim.

Scope compared with #1357 supported relations (existence of monotone population), #1472 quantile minimum line cost, #1214 gross flow and total variation, #1706 ordered treatment example, #1612 trimming bounds, and separate ID83 linear observed-margin work. The present finite binary table is explicit and all intermediate benefit values attain, including zero-mass cells. No new dependencies or changes to native APIs. Pinned MEL main c4b8d5674cfe2186e4783210e0c020e6f38fd546; Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Verification (local only, no hosted CI or upstream PR):
- Focused native test build: 3403 jobs passed. Three inherited FinDist.Basic deprecation warnings; zero in the new modules.
- Both exact new source/test files passed direct `lake env lean -DwarningAsError=true` checks.
- Importing `Molecule84Audit.lean` passed warning-fatal. Twenty named declarations audited (12 production, 8 regression; one axiom-free, all others only propext, Classical.choice, Quot.sound).
- Separate sequential `lake env leanchecker --verbose` target-module replays passed exit 0 for production and regression; pinned dependencies loaded, not a fresh transitive closure replay.
- Independent exhaustive integer-count enumeration with total N=1..20: 10,625 tables, 3,310 marginal pairs; no disagreement for exact beneficiary range or net/second moment identities.
- Source SHA256: 2a996b8d3c2791b97630caec1cb97d03858c8157d1f0389c593e3fcf0730405b
- Test SHA256: 41f0330462e74eae6413d8c7681680208b8cd871b2990dfaffc9cd299330de3b
- Audit SHA256: b60cbf63b751eeb984ef84c800826fa6d405da71df8b35441df68e92979eddb3

AI-assisted formalization and independent verification. Held fork source only; not merged or submitted upstream.
