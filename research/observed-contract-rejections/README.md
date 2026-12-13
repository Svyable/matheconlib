# Observed contract rejections

A single choice function is observed on a baseline `X`, an arbitrary family of
fixed menus, and all singleton offers against `X`. If the prescribed rejection
set is `R`, the sharp restriction on each fixed menu `Y` is
`|(X ∪ R) ∩ Y| ≤ |X|`. The sufficient construction chooses all contracts
outside `X ∪ R` and uses a single priority quota of `|X|` inside; the priority
places every baseline contract before every prescribed reject. The one-incumbent
pair-data case is exactly a vertex-cover characterization. More generally, one
observation of size `|X| + 1` per edge, using baseline padding, embeds every
nonempty-edge hypergraph of rank at most `|X| + 1`; the possible blockers on
the tested vertices are exactly the hitting sets. No priority claim.

The finite-menu representation is needed for the constructive converse. The
necessary bound also applies to the existing `ChoiceFunction` via the exact
finite-menu adapter. This does not assert market-level stability under joint
completion or replace the library's separate `JointPreservation` result.

## Weighted inference

For each tested outsider, compare menus containing that outsider by inclusion.
Nestedness there suffices, even if incomparable menus share incumbents. Starting
from the baseline, scan outsiders by decreasing nonnegative blocker cost. Insert
a refusal whenever every budget still holds. The returned complement has a
rationalizing choice rule and minimum cost among all such rules. This covers
ties and repeated tests. The comparison is deterministic given the input list.

To see the exchange, try adding a refusal to a rival completion. If this would
break any budgets, take the smallest affected menu. Its extra occupant outside
the current prefix can be displaced in all affected menus at once. That
occupant costs at most as much as the current outsider. This is the capacity
presentation in Fife and Oxley, [Laminar matroids, §1](https://www.math.lsu.edu/~oxley/LaminarMatroids_revised.pdf).
The Lean proof derives exchange directly.

With baseline {0} and costs (2, 3, 2), the pair menus {1, 2} and {2, 3}
make the scan return {1, 3}, costing 4. Blocking only 2 costs 3. Adding
{1, 3} invalidates the cheaper competitor. The tests check every subset for
this triangle and also exercise the public minimum theorem on nested data.

## Replay

```sh
lake exe cache get
lake build MathEconLibTest.Matching.LaminarBlockers
lake env bash research/observed-contract-rejections/check.sh
```

The checker audits the original 24 named proofs and eight additional theorems.
