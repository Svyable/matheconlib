# Network formation: mutual-consent strategic game bridge

Design-only follow-up to [#475](https://github.com/matheconlib/matheconlib/issues/475)
and [the formation contract](NetworkFormationDesign.md). This is not an
extension of the pending first implementation scope. No Lean code or
maintainer approval is claimed. No external Lean proof has been adapted.

## Economic setup and references

Myerson-style simultaneous costless link announcements: each agent chooses
which other agents to link to; an undirected link exists precisely when both
endpoints announce it. Either endpoint can withdraw its announcement.
Payoffs depend only on the realized graph, not failed announcements.
No costs of proposals, transfers, capacities, or exogenous link restrictions.

References: Jackson and Wolinsky (1996), *A Strategic Model of Social and
Economic Networks*, JET 71, 44–74, [DOI](https://doi.org/10.1006/jeth.1996.0108).
Calvó-Armengol and İlkılıç (2009), *Pairwise-stability and Nash equilibria in
network formation*, International Journal of Game Theory 38, 51–79,
[DOI](https://doi.org/10.1007/s00182-008-0140-7). The latter explicitly
distinguishes one-link stability from multi-link severance in the mutual
consent game. The exact additive specializations below are derived here as
proposed library results; no novelty or full-paper formalization is claimed.

## Minimal implementation contract

For an arbitrary type I, let A i = ({j : I // j ≠ i} → Bool).
Alternatively use Set {j : I // j ≠ i} if it makes the proof interface
cleaner. Choose one representation after testing; a full I → Bool row
has irrelevant diagonal bits and is not needed. Profile = ∀ i, A i.
Realized graph R(p) has adjacency iff i≠j and both p i j and p j i
consent. This is directly a Mathlib SimpleGraph. Canonical profile
c(G) announces exactly the neighbors in G; R(c(G))=G.
Use local classical decidability for a noncomputable canonical profile;
do not require decidable adjacency on every input graph.

Construct the existing MathEconLib.GameTheory.StrategicGame I A ℝ by
payoff i p = u i (R(p)). Do not create a second Nash predicate.
[Strategic.Basic at inspected upstream revision](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/GameTheory/Strategic/Basic.lean)
provides StrategicGame.isNash_iff, Function.update semantics and
Strategy.le_iff. Lean signatures to be elaborated after agreement;
only require DecidableEq I for existing Nash API, not for economics.
No finite-agent assumption until finite additive sums.

## A. General payoff bridge (all undirected graphs allowed)

Define multi-severance resistance of G: for every i and every K≤G with
all edges removed from G incident to i, u i K≤u i G.
This can be expressed via existing adjacency and graph order, without
a set-of-deviations carrier. Prove:

1. A unilateral deviation from c(G) realizes precisely a graph K≤G
   obtained by removing an arbitrary subset of i's incident edges.
   Forward: other players consent only to existing links. Reverse:
   let i announce its neighbors in K, other rows unchanged.
2. The canonical profile is Nash iff G is multi-severance resistant.
3. A graph is realized by *some* Nash profile iff it is realized by
   its canonical Nash profile, equivalently iff it is multi-severance
   resistant. Forward: at any realization, i can withdraw exactly
   the announcements corresponding to a chosen subset of existing
   incident edges; retain all other announcements. This produces K,
   regardless of unreciprocated offers. Reverse: result 2.
4. All-refuse is always Nash because no unilateral proposal can form
   a link. The empty graph need not be pairwise stable.
5. Pairwise stability plus Nash implementability equals multi-severance
   resistance plus absence of blocking single-link additions. This is
   the graph-level distinction often called pairwise Nash stability;
   state the exact convention instead of importing ambiguous names.

One-link deletion resistance alone is insufficient in general.
A local sufficient bridge: if the gain from deleting any subset of
incident links is at most the sum of the respective one-link deletion
gains evaluated at the original G, then one-link resistance implies
multi-severance resistance. Do not assume this inequality as part of
the definition of a network; additive payoffs satisfy equality.

### Nonadditive counterexample

Three vertices 0,1,2. Let x=Adj(0,1), y=Adj(0,2), z=Adj(1,2).
Center payoff = 1 if x+y=0, -1 if x+y=1, 0 if x+y=2.
Leaf 1 payoff x-z; leaf 2 payoff y-z. At x=y=1,z=0 the center
loses from either single deletion, both leaves lose from deleting their
edge, and the leaf-leaf addition hurts both. Hence the star is pairwise
stable. But removing both center links raises its payoff from 0 to 1.
No Nash profile can realize this star. This is a concrete counterexample
to the unconditional implication from pairwise stability to Nash outcomes.

## B. Complete additive equilibrium images

For finite I and u i G = b i + sum of w i j over neighbors, use L,H
from the formation contract and define S by distinct endpoints with
w i j>0 and w j i>0. Then S≤L≤H.

### B1. Nash outcomes: [bottom,H]

A profile is Nash iff for each ordered pair i,j of distinct agents
whose j-to-i announcement is true:
- if w i j>0, i must announce j;
- if w i j<0, i must refuse j;
- if w i j=0, either is optimal.
Where j refuses i, i's announcement has no payoff effect.
Proof: any unilateral payoff change is a sum of independent changes on
reciprocally available edges. Each individually optimal choice maximizes
the finite sum; otherwise changing one bit is profitable.

Every realized link at Nash has both endpoint weights nonnegative.
Conversely if G≤H, its canonical profile is Nash, since unilateral
changes can only sever nonnegative links. Thus the full Nash outcome
set is the graph interval [bottom,H], not [L,H].

### B2. Weakly dominant strategies: [S,H]

A row weakly dominates every alternative iff it announces every
strictly positive-value neighbor and refuses every strictly negative-value
neighbor, with arbitrary zero-weight announcements. Sufficiency follows
from B1 for all opponent rows. Necessity follows by constructing a row of
the relevant other player that reciprocates and comparing a single-bit
deviation. Reuse StrategicGame's existing weak dominance convention;
not strict dominance or the strict part of weak dominance.

The outcome graphs of profiles consisting of weakly dominant strategies
are exactly S≤G≤H. To realize any such G, take forced positive and
negative announcements and choose zero-weight announcements to achieve G.
For a missing edge in H minus S at least one endpoint has zero value
and can refuse it; for an edge outside H a negative endpoint refuses.
No new dominance concept. The inclusion
[L,H] ⊆ [S,H] ⊆ [bottom,H] can be strict at both steps.
If no off-diagonal weight is zero, S=L=H, so the dominant-strategy
outcome is unique, while Nash outcomes can still be multiple.

### B3. Nash plus two-agent weak-Pareto deviation resistance: [L,H]

For this theorem only, a pair deviation permits two distinct agents
to change their entire announcement rows, holding others fixed;
both deviators weakly gain and one strictly gains. A deviator is allowed
to retain its old row. This is not existing IsStrongNash (which uses a
different strict-gain condition), not a single-edge-only definition, and
not the same as general graph-level pairwise Nash stability.

For any additive profile p, the following are equivalent:
(i) p is Nash and has no such blocking pair deviation;
(ii) p is Nash and R(p) is pairwise stable.

Forward: a missing mutually beneficial edge can be inserted by setting
just the two reciprocal bits; the pair gains accordingly. Nash already
excludes profitable existing-link severance. Reverse: at Nash every
change affecting a deviator's links to outsiders has nonpositive net
value, since outsiders' rows stay fixed and B1 holds for each such link.
Deleting the internal pair edge also gives nonpositive endpoint gains
because an existing Nash link is mutually nonnegative. Thus a blocking
pair deviation requires creating the missing internal edge, and both
of its endpoint values must be nonnegative with at least one positive.
That is ruled out by pairwise stability. This argument uses additivity,
not merely local stability.

Taking canonical profiles of stable graphs establishes the exact image
[L,H]. This gives a strategic foundation for the previously proposed
stable-network lattice and adjustment theorem. It does not require a
general coalition-game library; whether a local pair-deviation relation
merits public API should be decided by a second actual client.

### B4. Why the refinement stops at pairs

On Fin 3 set w(0,1)=w(1,2)=w(2,0)=2 and reverse values -1.
All edges are individually unacceptable to one endpoint, so L=H=empty.
The all-refuse profile is Nash, pairwise stable and has no blocking pair
deviation by B3. But all three agents simultaneously announcing each
other creates the complete graph and raises each payoff by 1.
Therefore pair-refined Nash does not imply strong Nash, even in the
additive model. No coalition-wide equilibrium claim.

## Acceptance and verification

Proposed leaf module Networks/Formation/Consent.lean, importing the
agreed Formation definitions and GameTheory/Strategic/Basic only. No
reverse import into foundational game theory. First prove outcome and
canonical-profile bridges; then additive best response, image and
pair-refinement results; keep any general dominance/coalition helpers
out of core until their reuse is established. Separate reviews from
#475 initial definitions; coordinate #465 (dominance), #246 (relabeling)
and #322 (welfare) as relevant. Review exact public API before writing
Lean proofs, then checked examples, public signature pins, umbrella
imports, lake build and proof integrity.

Boundary tests: empty and singleton agent types (one profile and graph);
two-agent positive-positive (empty Nash, edge pairwise stable);
positive-zero (empty dominant outcome possible, not stable);
zero-zero (both stable, both dominant outcomes);
positive-negative (edge forbidden at Nash); negative-negative;
nonadditive multi-severance obstruction and additive 3-coalition obstruction.
No assumption of strictly positive utility or symmetric directed weights.

Reproducible bounded evidence:
`node docs/network_consent_checks.js` from repository root. Executed
the same JavaScript function in a JS runtime. It enumerates all 4,096
directed weight profiles with weights in {-1,0,1,2} on three agents and
all 64 directed announcement profiles for each. For each it checks
Nash by all four possible own rows, two-agent deviations by all 16
possible pairs of rows, weak dominance by all opponents' profiles,
and compares outcome sets against independently computed S,L,H.
The nonadditive example also checks all eight graphs for the general
multi-severance bridge. Results:

| Quantity | Count |
| --- | ---: |
| Weight profiles | 4,096 |
| Weight/announcement profiles | 262,144 |
| Nash profiles | 68,921 |
| Nash with no blocking pair deviation | 24,389 |
| Weakly dominant strategy profiles | 15,625 |
| Nash profiles with nonstable outcomes | 44,532 |

All assertions passed, including the strict separation examples.
These are counts of profiles across economies, not distinct graphs,
and are not a proof of arbitrary finite I. No Lean elaboration,
CI or upstream implementation approval is claimed.
