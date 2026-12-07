# First network formation contribution: proof and acceptance checklist

Status: design-only implementation preparation for
[upstream #475](https://github.com/matheconlib/matheconlib/issues/475).
Read [formation](NetworkFormationDesign.md) and [prior art](NetworkPriorArt.md)
first. No maintainer agreement yet; no Lean source or claimed elaboration.
Freeze the first package at local pairwise stability and additive
characterization. Welfare, dynamics, consent and transfers remain follow-ups.

## 1. Minimize the proof surface

One proposed namespace: MathEconLib.Networks.Formation. Use
SimpleGraph I and u : I → SimpleGraph I → ℝ. No new graph carrier,
game structure, strategy space, edge orientation, or equilibrium hierarchy.
No finite-agent or decidability assumption on local stability. Use
[Fintype I] for finite payoff sums; introduce classical decisions locally
inside noncomputable definitions/proofs. Do not require [Nonempty I].

Prefer the indicator-sum implementation of additive payoff:

    u i G = b i + ∑ j : I, (if G.Adj i j then w i j else 0)

This is mathematically identical to summing over G.neighborFinset i.
It avoids exposing a graph-dependent Fintype instance for the neighbor
set in the canonical definition. The choice of implementation is proposed
for review, not an additional public payoff representation. If a client
needs the neighbor-sum form, prove the equality from Finset.sum_filter
and SimpleGraph.mem_neighborFinset. Do not implement two payoff functions.

Use SimpleGraph.fromRel for L and H, with symmetric predicates:
    rH i j = 0 ≤ w i j ∧ 0 ≤ w j i
    rL i j = rH i j ∧ 0 < w i j + w j i
The constructor adds distinctness and symmetrizes. Prove the exact
adjacency iff by symmetry (and commutativity of addition).
No manual proof-bearing graph wrapper.

## 2. Pinned source dependencies

Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679:
- [SimpleGraph.Basic lines 93–141](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L93-L141):
  graph carrier, fromRel, fromRel_adj, graph finiteness.
- [SimpleGraph.Basic lines 226–259](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L226-L259):
  sup_adj and sdiff_adj (definitionally adjacency disjunction/conjunction).
- [SimpleGraph.Operations lines 135–166](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Operations.lean#L135-L166):
  edge_adj, edge_comm, edge_le_iff.
- [Finset big operators lines 333–355](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L333-L355):
  prod_filter and prod_eq_single_of_mem generate sum_filter and
  sum_eq_single_of_mem via to_additive.
- [Finset big operators lines 773–782](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L773-L782):
  mul_prod_erase/prod_erase_mul generate add_sum_erase/sum_erase_add.
- [SimpleGraph.Maps lines 126–216](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Maps.lean#L126-L216):
  comap_adj and Equiv.simpleGraph for transport.

These were inspected in source; generated additive names and minimal
imports must still be checked in Lean after design agreement. First
attempt public imports SimpleGraph.Operations and the real payoff type;
private imports for tactics and finite sums as required. Follow current
module/public import conventions and do not expand global imports merely
to get a tactic.

## 3. Proof DAG (mathematical proofs, not elaborated scripts)

A. Local stability:
- Use the ordered-pair predicate from the formation contract.
- Rewrite deletion as no strict endpoint gain. Because edge_comm
  and adjacency symmetry, quantifying ordered i,j handles both endpoints.
- For insertion with i≠j and absent edge, let gains x,y be the two payoff
  differences. The ordered condition is x>0 ⇒ y<0 and y>0 ⇒ x<0.
  Over the reals this is equivalent to not (x≥0 and y≥0 and (x>0 or y>0)).
- Transport stability under e : I ≃ J using adjacency, edge_comm,
  and the fact that graph relabeling preserves edge insertion/deletion.
  Define transported payoff inline through e.symm and e.simpleGraph.symm;
  do not add a generic transport API unless another client needs it.

B. One marginal identity instead of two separate proofs:
For distinct i,j, let G+ = G ⊔ edge i j and G- = G \\ edge i j.
Then for every G (regardless of whether ij initially exists),
    u i G+ - u i G- = w i j.
Indeed G+.Adj i k and G-.Adj i k agree for k≠j by sup_adj, sdiff_adj
and edge_adj (including k=i). At k=j, the former is true and latter false.
Split both finite sums into the j term and the sum over univ.erase j.
The latter sums agree by sum_congr; baseline cancels. Derive the reverse
endpoint identity by swapping i,j and edge_comm. Derive the present-edge
deletion gain -w i j and absent-edge insertion gain w i j using the
Mathlib idempotence lemmas sup_edge_of_adj and sdiff_edge.
Keep local marginal identities available to downstream examples, but
do not export generic finite-sum helper lemmas without another client.

C. Main theorem:
    IsPairwiseStable (additivePayoff b w) G ↔ L(w) ≤ G ∧ G ≤ H(w).
Forward: for every present ij, deletion inequalities plus B imply
both w i j and w j i≥0, so G≤H. For every edge of L, absence would
give both weak gains and a strict gain, violating A, so L≤G.
Reverse: G≤H rules out profitable severance at either endpoint.
L≤G rules out a blocking absent edge by the definition of L and B.

D. Corollaries:
- L≤H directly by adjacency. Thus L and H themselves stable; L is
  least and H greatest. State these before optional uniqueness results.
- Unique stable graph iff L=H, since both endpoints of the interval
  are stable. L=H iff no distinct pair with both weights zero:
  H minus L consists exactly of mutually zero pairs.
- Optional sup/inf closure follows from the interval inequalities;
  do not create a new CompleteLattice instance or count stable graphs
  in the first PR. Counting, dynamics, welfare and payments are separate.
- All statements cover empty/singleton types without extra hypotheses.

Suggested scope: one Basic file and one Additive file, or one small
module if the final proof size warrants it. Names provisional. Main
theorem and example required; split imports and exports only if useful.

## 4. Representative checked-theorem application to implement

Use Fin 3, baseline (3,-2,4) and weight matrix

    [[7, 2, 0],
     [0, 9, 2],
     [0,-1,11]]

Diagonals deliberately nonzero; no self-links. Edge 01 is required
(one endpoint indifferent), 02 optional (both indifferent), 12
forbidden (one endpoint loses despite positive combined surplus).
L=edge 0 1; H=edge 0 1 ⊔ edge 0 2.

Prove L/H equalities by extensionality, finite vertex cases and exact
arithmetic. Apply the named main characterization to show L,H stable;
prove every stable G is one of these two using graph extensionality
and the adjacency cases. Also show a graph containing 12 is unstable,
and bottom unstable. The example must apply the named theorem, not
just prove a similar fact by direct brute force. Do not use native_decide.
Use fin_cases, norm_num, simp and existing lemmas as appropriate.

Independent exact arithmetic checked in this design session:

| Edges | Payoffs (0,1,2) | Stable? | Blocking toggles |
| --- | --- | --- | --- |
| none | (3,-2,4) | no | 01 |
| 01 | (5,-2,4) | yes | none |
| 02 | (3,-2,4) | no | 01 |
| 01,02 | (5,-2,4) | yes | none |
| 12 | (3,0,3) | no | 01,12 |
| 01,12 | (5,0,3) | no | 12 |
| 02,12 | (3,0,3) | no | 01,12 |
| 01,02,12 | (5,0,3) | no | 12 |

All 48 ordered-endpoint marginal identities across eight graphs and
three unordered pairs also passed. This is not a Lean test run.
The worked example can later demonstrate welfare 7 vs optimum 8,
but that is not needed in this first theorem application.

## 5. Acceptance gates (in order)

- Maintainer agreement on #475 and the representation choice; confirm
  no overlapping assignment or declaration since prior-art audit.
- Obtain pinned Lean/Lake; fresh checkout based on upstream main;
  confirm lake-manifest revision and download matching mathlib cache.
- Elaborate only the local stability predicate and exact adjacency facts;
  check public import/signature conventions, then prove marginal identity.
- Prove main theorem and endpoint corollaries, then named worked example.
- Add boundary regressions (empty, singleton, (1,0), (0,0), (2,-1));
  no duplicate proof hierarchy. Check public imports and regenerate
  umbrella imports by repository script.
- Run lake build and proof-integrity audit per CONTRIBUTING.md;
  verify only allowed axioms and no forbidden proof placeholders.
  Record exact commit and results. CI independently required.
- Open a bounded PR referencing #475 only after agreement, with
  source/section locators and exact theorem coverage. No unrelated changes.

Environment check in this session: lean, lake and elan not on PATH;
local filesystem search did not find them; git ls-remote to GitHub
failed with DNS resolution error. Node is available. No toolchain
installation, Lean elaboration, proof-integrity audit or CI claimed.
This design-only commit does not bypass the upstream review gate.

## 6. Extended boundary and relabeling regression

Run `node docs/network_formation_boundary_checks.js`. The same check function
was executed in a JavaScript runtime on 2026-12-07. This is a bounded
arithmetic oracle, not a Lean proof, and requires no added dependencies.
For each unordered pair independently choose one of six directed value
patterns: (2,0), (0,2), (0,0), (2,-1), (-1,2), (-1,-1).
Enumerate every resulting weight profile and every simple graph for n=0..4.
Nonzero diagonals and nonconstant baselines are included. Calculate payoff
vectors from realized edges, then compare the directly computed set of
blocking toggles to (L minus G) union (G minus H). Check both endpoint
marginal identities for each potential edge, and verify the canonical
projection is stable.

| Agents | Weight profiles | Graph/profile cases | Endpoint marginal checks | Stable graph/profile cases |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 | 1 |
| 1 | 1 | 1 | 0 | 1 |
| 2 | 6 | 12 | 24 | 7 |
| 3 | 216 | 1,728 | 10,368 | 343 |
| 4 | 46,656 | 2,985,984 | 35,831,808 | 117,649 |

Additionally check all 24 permutations of a separate four-agent example
on all 64 graphs (1,536 relabeling cases): the relabeled payoff vector
and blocking-edge set must exactly equal their transported originals.
Explicitly test that (2,0) blocks an absent edge while (0,0) does not.
All assertions passed. The enumerated six patterns are representative
of the relevant consent boundaries, not an exhaustive real-weight domain;
positive-positive and other weight magnitudes are included in the earlier
three-agent oracle and the separate relabeling example.

The first package remains frozen. No additional upstream comment or
implementation PR is warranted until feedback arrives.
