# Bilateral compensation and constrained network efficiency

Design-only follow-up to [#475](https://github.com/matheconlib/matheconlib/issues/475),
[formation](NetworkFormationDesign.md), [consent](NetworkConsentDesign.md), and
[prior art](NetworkPriorArt.md). No expansion of the first PR scope; no Lean
implementation or maintainer approval claimed.

## Prior art and precise scope

Francis Bloch and Matthew O. Jackson (2007), *The Formation of Networks
with Transfers among Players*, JET 133(1), 83–110,
[DOI](https://doi.org/10.1016/j.jet.2005.10.003).
[Author-hosted draft](https://web.stanford.edu/~jacksonm/nettransfer.pdf),
Corollary 1, printed pp.17–18, visually checked: with link separability
and no externalities, direct-transfer pairwise equilibrium outcomes are
exactly efficient networks. This is direct prior art for the efficiency
connection. Their strategic announcement game is NOT implemented here:
we construct an ex ante, graph-independent schedule of balanced bilateral
transfers on potential edges, paid only on realized edges. Our constrained
and minimum-volume statements below are elementary derived targets;
no exact prior-art match or novelty is asserted. No external Lean code
adapted. The original paper also distinguishes indirect and contingent
transfers; those and budget constraints across multiple edges are excluded.

## Local scalar lemma

For real a,b and cap B≥0, t is a payment from the first endpoint to the
second. Adjusted values are a-t and b+t. Both nonnegative iff -b≤t≤a.
Feasible payments satisfying |t|≤B exist iff
a+b≥0 and m(a,b)≤B, where m(a,b)=max(0,max(-a,-b)).
There exists a feasible payment giving a strict gain over zero to at
least one endpoint iff a+b>0 and m(a,b)≤B.

Proof: feasibility requires the closed intervals [-b,a] and [-B,B]
to intersect. The inequalities are equivalent to a+b≥0, a≥-B,
b≥-B. The unique closest feasible payment to zero, when feasible,
is the projection of zero onto [-b,a], namely
  t* = a if a<0; -b if b<0; 0 otherwise.
Both negative cannot occur when a+b≥0. Verify |t*|=m and uniqueness:
if a<0, every feasible t≤a<0, with equality minimizing |t|;
if b<0, every feasible t≥-b>0; otherwise zero is feasible.
For positive surplus the adjusted values sum to a positive number,
so at least one is strictly positive; for zero surplus both are zero.
Tie boundaries matter: feasibility and acceptance allow zero, not
strict positivity at both endpoints. For negative surplus no payment
can make both nonnegative.

For an infeasible pair choose t=0; at least one endpoint must have
negative adjusted value (if both original values were nonnegative,
feasibility would hold for B≥0). The whole schedule is antisymmetric:
t(b,a)=-t(a,b), including the infeasible branch. On diagonal set t=0.
Avoid quotient orientation issues by storing an ordered antisymmetric
function; only if summing over unordered edges descend |t| via symmetry.

Proposed lean scope: first scalar lemma and explicit witness, real
arithmetic with max/abs and case splits; no new transfer carrier needed.
Signatures and names are not elaborated.

## Finite network with a common per-link cap

Let I finite, arbitrary directed w, additive baseline b, SimpleGraph I.
For distinct i,j write s_ij=w_ij+w_ji, m_ij=m(w_ij,w_ji).
Define F_B as the graph of all distinct pairs with s≥0 and m≤B,
and P_B as the graph of those with s>0 and m≤B. Use the already
proposed additive stability interval after applying the constructed
schedule to each pair. Net welfare is unchanged for every graph:
opposite endpoint payments cancel on each realized edge. This follows
from the finite sum of combined endpoint values, not from an assumed
global cash pool.

The main theorem targets:

1. The adjusted stable graphs are exactly P_B≤G≤F_B.
2. These are precisely the welfare maximizers among graphs K≤F_B.
   Here feasibility means each realized edge can separately satisfy
   both endpoints with a capped balanced payment. It is not a global
   budget or unrestricted welfare maximization. Proof: each positive
   feasible edge contributes positive surplus, zero edges are optional,
   and no negative edge is feasible.
3. With P the graph of all positive-surplus pairs, unrestricted optimal
   welfare minus capped optimal welfare is the sum of s_ij over
   edges with s_ij>0 and m_ij>B. Sum each unordered edge once.
   At B=0 this recovers the original additive welfare loss.
   Increasing B yields nested feasible/required graphs and weakly
   decreasing loss; no continuity in B is asserted.
4. The smallest common per-link cap supporting unrestricted efficiency
   is B* = max({0} ∪ {m_ij : distinct i,j with s_ij>0}).
   Use a finite maximum with explicit zero (empty agent types, singleton,
   or no positive edges). For every B≥0, capped and unrestricted optimal
   welfare coincide iff B≥B*. Necessity: omitting any positive surplus
   strictly reduces the finite sum; sufficiency: every positive pair
   then feasible. This is an exact threshold, not a search algorithm.
5. For a given feasible graph, the smallest total absolute realized
   payment (counting each edge once) equals sum_{ij∈G} m_ij, attained
   uniquely on realized edges by the scalar projection. No claim about
   transfers on absent edges. Among unrestricted efficient graphs,
   minimum volume is M*=sum_{ij:s_ij>0} m_ij, attained at P when B≥B*;
   optional zero-surplus edges can require positive compensation, so
   including them may increase volume. Equality can be nonunique as
   a graph. Volume measures internal payment magnitude, not money
   destroyed, public subsidy, or net resource cost.

A separately negotiable model could treat an existing edge's actual
payment as state and let missing edges negotiate any capped payment.
Its outcome characterization follows by the same scalar lemma,
but not by definition of the fixed-schedule model. Do not identify the
schedule theorem with a full strategic equilibrium theorem from
Bloch–Jackson: their offers/demands and deviation semantics differ.

### Examples and limits

- (2,-1): t*=1, adjusted (1,0); positive surplus 1 recovered at B≥1.
- (1,-1): t*=1, adjusted (0,0); zero surplus, optional if B≥1.
- (-2,1): s<0, no feasible compensation.
- (0,0): t*=0, optional without payment.
- Externality obstruction: one possible edge between agents 0,1 gives
  each endpoint -1 and outsider 2 receives +3. Social surplus +1,
  but bilateral balance cannot make the endpoints both willing.
  No theorem of efficient arbitrary-network formation is claimed.
- A cap on the sum of payments across all edges is different from a
  per-link cap. Selecting links then has a knapsack-type coupling;
  independence, lattice interval and individual thresholds need not apply.

## Verification evidence

Run `node docs/network_transfer_checks.js`. Same JS check function
executed in a JS runtime, enumerating endpoint values {-2,-1,0,1,2},
integer caps {0,1,2}, and a half-integer transfer grid, with exact
integer-scaled arithmetic. All assertions passed.

| Quantity | Count |
| --- | ---: |
| Scalar endpoint/cap cases | 75 |
| Three-agent weight profiles | 15,625 |
| Graph/weight/cap combinations | 375,000 |
| Weight/cap optimum comparisons | 46,875 |
| Feasible unrestricted-optimal graph/cap cases checking minimum volume | 62,776 |

The oracle checks scalar feasibility/strictness, unique minimum absolute
payment, antisymmetry, stable-graph image vs independently enumerated
feasible graph welfare maxima, lost-surplus formula, cap threshold and
minimum volume on feasible efficient graphs. It uses a finite rational
grid, not arbitrary real payments or Lean proof. General mathematical
proof sketches above establish intended scope, not kernel verification.

## Integration

After #475 agreement and core additive/welfare results, propose a
leaf module Networks/Formation/Transfers.lean. Reuse SimpleGraph,
the additive payoff and stability theorem, existing welfare
maximization interface after #322 review, and finite graph edge sums.
No new bargaining, money, coalition, or strategic-transfer game framework.
Prove the scalar lemma first, then cancellation, interval and optimum
theorems, then exact cap and volume. Add a named checked theorem example
for (2,-1), (1,-1), and a three-agent externality obstruction. Review
with maintainers before introducing the public API; use standard
Lean build, import and proof integrity gates. This document is not
a request to expand the pending first package.
