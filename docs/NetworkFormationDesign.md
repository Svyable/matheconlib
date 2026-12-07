# Economic networks: formation foundation contract (proposal)

Status: design only; no Lean declarations added or approved. Parent upstream
[design index #234](https://github.com/matheconlib/matheconlib/issues/234);
scoped proposal [#475](https://github.com/matheconlib/matheconlib/issues/475).
Base inspected: upstream 6795adb2db3a7ee7295d4c6481c13b06a95d4527.
Mathlib pin: 56a005855ea17e0b0958f73ec801ae140b0a1679 (Lean 4.35.0).
Original economic source: Jackson and Wolinsky (1996), *A Strategic Model of
Social and Economic Networks*, JET 71, 44–74,
[DOI](https://doi.org/10.1006/jeth.1996.0108),
[paper](https://www.math.cmu.edu/~af1p/Teaching/INFONET/Papers/NetworkGrowth/jackson-wolinsky.pdf),
§2.3 p.48 and §3.1. No external Lean proof has been adapted.

## First package: local link incentives

Use `SimpleGraph I` and payoff `u : I → SimpleGraph I → ℝ`. A wrapper is
not necessary for the first theorems; consider a structure only when an actual
client needs multiple pieces of model data. No finite-agent requirement for
local stability; no restrictions on payoff signs, anonymity, or externalities.

For distinct i,j put E = SimpleGraph.edge i j, G+ = G ⊔ E, G- = G \ E.
These are existing Mathlib operations, not new graph abstractions. The ordered
pair quantification is symmetric, so the deletion condition can mention just
endpoint i. Addition is blocked when both endpoints weakly gain and one strictly
gains, including a strict gain paired with indifference. Both indifferent is
not a blocking move. Neither coalition deviations, side payments nor strategic
proposal-game Nash equilibrium is part of this notion.

Proposed Lean signature (not elaborated):

~~~lean
def IsPairwiseStable (u : I → SimpleGraph I → ℝ) (G : SimpleGraph I) : Prop :=
  (∀ i j, G.Adj i j →
    u i (G \ SimpleGraph.edge i j) ≤ u i G) ∧
  (∀ i j, i ≠ j → ¬ G.Adj i j →
    u i G < u i (G ⊔ SimpleGraph.edge i j) →
    u j (G ⊔ SimpleGraph.edge i j) < u j G)
~~~

Targets: symmetric no-block characterization (both endpoints on deletion;
both weak gains and one strict on addition); invariance under agent relabeling
via graph equivalence and transported payoff; do not add a duplicate equilibrium
hierarchy. All candidate graphs permitted initially. Feasible graph restrictions,
multi-link severance, side payments and consent protocols are separate designs.

Pinned mathematical APIs inspected:
- [Operations.lean:135–188](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Operations.lean#L135-L188):
  edge, edge_adj, edge_comm, edge_self_eq_bot, sup_edge_of_adj, sdiff_edge.
- [Basic.lean:469–558](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L469-L558):
  edgeSet, mem_edgeSet, edgeSet_subset_edgeSet, edgeSet_sup/inf/sdiff.
- [Finite.lean:168–244](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L168-L244):
  neighborFinset, mem_neighborFinset, degree. Check local classical
  decidability and graph-specific Fintype instances when elaborating.
- [Maps.lean:203–216](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Maps.lean#L203-L216):
  `Equiv.simpleGraph`, its inverse and composition. For e : I ≃ J, use
  u' j K = u (e.symm j) (e.simpleGraph.symm K); prove graph relabeling
  commutes with single-edge sup/sdiff via adjacency before transporting
  stability. No second graph isomorphism carrier.
- [Metric.lean:55–264](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L55-L264):
  edist_ne_top_iff_reachable, edist_eq_one_iff_adj, edist_eq_two_iff,
  dist_eq_zero_iff_eq_or_not_reachable. Never exponentiate an unguarded
  totalized nat distance for disconnected pairs.

## Second package: complete solution for additive link values

Finite I, arbitrary baseline b : I → ℝ and directed values w : I → I → ℝ.
Define u i G = b i + Σ j in G.neighborFinset i, w i j. Use finite sums
with local classical instances; no public decidability assumptions solely for
noncomputable definitions. Diagonal entries are irrelevant. Distinct vertices
only. The marginal value of toggling ij to absent/present is exactly w i j
for endpoint i, and similarly for j. Prove these identities from adjacency
and finite sums before the economic theorem.

Define graphs L and H by symmetric, irreflexive adjacency:
- L: i≠j, w i j≥0, w j i≥0, and w i j+w j i>0.
- H: i≠j, w i j≥0, w j i≥0.

Main theorem: IsPairwiseStable u G ↔ L ≤ G ∧ G ≤ H.
Proof: existing negative endpoint value gives profitable deletion; absent
mutually nonnegative link with a strict gain gives profitable addition.
Conversely those inequalities exclude both forms of blocking. Baseline cancels.
L≤H; both endpoints stable, every intermediate graph stable; least/greatest
stable graphs, uniqueness iff no distinct mutually-zero pair, binary
sup/inf closure. Optional pairs are exactly H minus L. These statements do
not imply existence or lattice structure for general network payoffs.

### Welfare result (separate reviewable follow-up)

Define W(G)=Σ i, u i G, using existing maximization primitives rather than a
new welfare hierarchy. For finite I:
W(G)=Σ i,b i + Σ e in G.edgeFinset, s(e),
where s({i,j})=w i j+w j i. Prove s well-defined on Sym2 by symmetry
(or use an ordered double sum first); every undirected edge contributes twice
at its endpoints, not twice to the displayed edge sum.

Let P (resp Q) be the graph of distinct pairs with s>0 (resp s≥0).
Then W-maximizing graphs are exactly P≤G≤Q. Proof: adding a missing positive
edge or deleting a negative one strictly raises W; conversely compare the
finite sums, or bound W by baseline plus the sum of all positive surplus.

A stable welfare maximizer exists iff for every distinct pair, positive
combined surplus implies nonnegative value to each endpoint. Indeed P≤H is
necessary and sufficient; L≤P and H≤Q, so if P≤H then P is stable and
maximizing. In fact every stable graph is then welfare maximizing, since
L=P in this case and every optional link has zero surplus.
All stable graphs have the same welfare even without compatibility.
Exact efficiency loss = sum of positive combined surplus over excluded
pairs with a negative endpoint. This is an unnormalized utilitarian
comparison for the supplied cardinal payoffs, not Pareto efficiency or
a transferable-utility result. Transfer prices and compensation excluded.
Check whether #322 provides the relevant existing welfare interface before
adding any public welfare declaration.

### Acceptance cases

- empty and singleton agent types: stability vacuous, one graph;
- two endpoints: (1,0) forced; (0,0) optional; (2,-1) forbidden but positive
  surplus; (-1,-1) forbidden; (1,-1) forbidden and zero surplus;
- arbitrary baseline and nonzero diagonal do not affect conclusions;
- asymmetric three-agent case with forced, optional and forbidden links;
- no general existence: on Fin 3 let x=Adj 0 1 and y=Adj 0 2, z=Adj 1 2.
  Agent 0 payoff=0; agent 1 payoff=1 if x≠y, else 0, minus 2*z;
  agent 2 payoff=1 if x=y, else 0, minus 2*z. Any z can be severed;
  with z absent, x or y always admits a blocking toggle (the center is
  indifferent). Prove all eight graphs unstable, not by assuming a dynamic
  convergence process.

### Constructive stability and exact selection (optional later package)

For finite I and the same additive link payoffs, define a strict adjustment
relation on graphs using the original payoff comparisons (not L/H membership):
delete an existing edge if either endpoint strictly gains, or insert an
absent edge if both weakly gain and at least one strictly gains.
Prove that an adjustment is exactly a toggle of one edge in
(E(L) minus E(G)) or (E(G) minus E(H)), using the marginal-value identities.
No waiting, neutral moves, simultaneous moves or arbitrary unilateral
formation. This is a relation, not a scheduling mechanism or a Nash game.

Define D(G) = |E(L) minus E(G)| + |E(G) minus E(H)| and
C(G) = (G ⊓ H) ⊔ L. Use Mathlib finite edge sets and graph lattice operations.
The following are proposed theorem targets, not compiled declarations:

1. D(G)=0 iff G is pairwise stable. The number of distinct admissible
   successor graphs equals D(G), since each defective unordered edge
   has exactly one corrective toggle.
2. Every adjustment G→K decreases D by exactly one and leaves C invariant.
   Each edge can be corrected at most once; other edge states are unaffected
   by a toggle. Thus no infinite strict-adjustment path exists.
3. A finite path ending at a graph with no successor has length D(G₀)
   and terminal graph C(G₀). Every maximal strict-adjustment path terminates;
   every finite prefix with positive D can be extended. Induction on D
   suffices. No scheduler fairness assumption is needed for paths consisting
   exclusively of admissible adjustments. A process allowing idle steps
   need not terminate without additional assumptions.
4. C is a monotone, idempotent retraction onto the graph interval [L,H].
   It adds required edges, removes forbidden ones, and preserves every
   optional mutually-zero edge. It is neither necessarily extensive nor
   necessarily contractive on the graph order.
5. With Hamming edge distance d(G,K)=|E(G) symmetric-difference E(K)|,
   C(G) is the unique stable graph minimizing d(G,K), with minimum D(G).
   Every stable K must differ from G on all defective edges, and differing
   on any optional edge increases distance strictly. This is an exact
   adjustment-cost statement for unit-cost edge edits, not a welfare claim.
6. Stable graphs correspond bijectively to subsets of E(H) minus E(L),
   via taking the union with E(L). Their number is 2^k, where k counts
   optional unordered edges. Do not count ordered endpoints twice.

Maximum path length is at most |E(complete)|=n choose 2, including n=0,1.
A deterministic enumeration algorithm could be a later client, with
computable weights and a finite enumeration; real-valued theorem data
alone do not make a computable comparison oracle. No algorithm or new
public path carrier is required for this contract.

Welfare is not a Lyapunov function for these moves: a link with values
(2,-1) is deleted at the negative endpoint's request, reducing total
welfare by one. The integer defect count, not total utility, certifies
termination. For nonadditive payoffs the earlier three-agent counterexample
has a directed adjustment cycle and no stable network. Do not generalize
this result to externalities, neutral toggles, capacity constraints or
arbitrary pairwise formation dynamics.

Keep this constructive result out of the first PR unless explicitly agreed;
the local stability and additive characterization remain the first scope.

## Third package: symmetric connections model

Finite I; δ,c real data, assumptions 0<δ<1 and c≥0 at theorem level.
u i G = Σ j, (if j≠i and G.Reachable i j then δ^(G.dist i j) else 0)
         - c * G.degree i.
No self benefit, zero unreachable benefit, cost paid by each endpoint.
Proofs should reuse Mathlib adjacency, reachability, distances and neighbor
sets. For card I≥3, exact stability for:
- complete: c≤δ-δ²;
- spanning star: δ-δ²≤c≤δ;
- empty: δ≤c.
These characterize the named graphs, not all stable networks.
For two agents the star and complete coincide and are stable iff c≤δ.

Three agents, δ=1/2, c=9/16: empty W=0 (stable);
single edge W=-1/8 (unstable); star W=1/4 (unstable);
complete W=-3/8 (unstable). Star center payoff -1/8, deletion gives -1/16.
Enumerate the eight labeled graphs or prove the four-class classification
via relabeling. Show existence of a stable graph and of welfare maximizers,
and disjointness of the sets. Do not advertise the full paper's global
classification or allocation-rule results.

## Architecture and gates

Proposed incremental layout:
Networks/Formation/{Basic,Additive}.lean, then Connections.lean and
MathEconLibExamples/Networks/Formation.lean plus MathEconLibTest public
imports and signature pins. Consider combining Basic and Additive in the
first PR if small; welfare and connections independently reviewed.
No new graph carrier, matrix class, foundational GameTheory imports or
production/matching migrations. Coordinate #152–154 contract networks,
#277 routing/population games, #444 input-output, #464 Markov laws,
#322 welfare. A future linear-quadratic network game should instantiate
StrategicGame and derive its Nash/fixed-point equivalence, not define Nash.

Before Lean implementation: maintainer agreement per CONTRIBUTING.md,
confirm relabeling API and overlap via signature index, choose minimal
namespace/imports, confirm any external formalization attribution if adapting.
For each accepted PR: worked named-theorem application, kernel-checked
regressions and public import tests, regenerate import lists, lake build,
proof integrity and no new warnings. Only standard permitted axioms.
No Lean/Lake executable was available in the local environment for this
design; no compilation or proof audit claimed.

## Reproducible bounded checks

Run `node docs/network_formation_checks.js` from the repository root.
The standalone regression oracle calculates payoffs and blocking toggles
directly and compares them with the proposed graph formulas. It is design
evidence only: not imported into Lean, not a CI gate, and not a proof.

Executed the same JS check logic in a JavaScript runtime, with results:

| Directed weight domain | Profiles | Graph/profile cases | Blocking transitions | Welfare-incompatible profiles |
| --- | ---: | ---: | ---: | ---: |
| {-1,0,1} | 729 | 5,832 | 7,776 | 0 |
| {-2,-1,0,1,2} | 15,625 | 125,000 | 180,000 | 3,458 |

All assertions passed: stability/welfare intervals, stable count,
compatibility, exact welfare loss, defect count, every maximal adjustment
path's length and endpoint, unique nearest stable graph, and the two
nonadditive three-agent examples. The first domain cannot generate a
positive-surplus link with a negative endpoint; the second explicitly
exercises that failure mode. Connections arithmetic is exact in units of
1/16; the check does not claim arbitrary-parameter validation. The
externality example checks all eight graphs. No general proof is inferred
from this finite enumeration.

A targeted public literature/Lean search found economic treatments of
pairwise stability and its distinction from Nash stability, but did not
establish an existing reusable Lean implementation of this package.
This is not an exhaustive audit. For the different solution concepts see
Calvó-Armengol and İlkılıç (2009),
[Pairwise-stability and Nash equilibria in network formation](https://doi.org/10.1007/s00182-008-0140-7).
No results from that paper are claimed here.
