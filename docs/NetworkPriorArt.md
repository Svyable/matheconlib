# Network economics prior-art audit — 2026-12-06

Scope: [formation](NetworkFormationDesign.md), [consent](NetworkConsentDesign.md)
at fork revision 3cb26a3c3e596bbc1245f59ea25290f3f4fa4ec2, upstream
[#475](https://github.com/matheconlib/matheconlib/issues/475).
This is a bounded AI-assisted literature and code audit, not an exhaustive
precedence determination. No claims of economic novelty, first Lean
formalization, proof completion, or upstream approval.

## Theorem-level economic attribution

| Target | Closest source and locator | Scope/assessment |
| --- | --- | --- |
| Pairwise stability | Jackson–Wolinsky (1996), §2.3 p.48 [paper](https://www.math.cmu.edu/~af1p/Teaching/INFONET/Papers/NetworkGrowth/jackson-wolinsky.pdf) | Direct classical definition: unilateral deletion, both weakly gain and one strictly for addition. Ordered quantification in our sketch recovers both endpoints. Arbitrary agent type is a Lean generalization of finite original. |
| Connections model and welfare | Same paper §3.1 pp.49–51, Props. 1–2 and Prop. 2 n.4 | Named-graph thresholds are specializations, including endpoints not stated in the strict-regime proposition. Three-agent δ=1/2,c=9/16 is an instance of the paper's incompatibility regime (δ<c<δ+(n−2)δ²/2), not a new economic impossibility. Do not claim full Props. 1–2. Star uniqueness only up to relabeling. |
| Additive stable interval L≤G≤H, count 2^k | Jackson–Wolinsky definition; Calvó-Armengol–İlkılıç (2009) marginal-payoff framework | Elementary derived specialization for graph-independent directed weights. No exact published interval/count locator established; novelty not claimed. |
| Welfare interval P≤G≤Q and loss | Jackson–Wolinsky §2.2, §3.1 | Separable additive specialization of total-value maximization. No exact prior loss formula located; elementary finite-sum result. Not Pareto efficiency without transfers. |
| Strict adjustment paths, cycles | Jackson–Watts (2002), [Caltech record](https://authors.library.caltech.edu/records/8x9xh-y9753); Chakrabarti–Gilles (2007), [DOI](https://doi.org/10.1007/s10058-007-0026-3) | Classical improving-path/ordinal network potential framework. D(G) and C(G) are explicit additive-case certificates. General convergence not claimed. |
| Nearest stable graph and exact path length | Same dynamics literature; separable graph-interval projection | Derived unit-edit metric statement; exact matching published theorem not identified. No firstness claim. |
| Consent game | Myerson (1991), Game Theory: Analysis of Conflict, p.448 (secondary locator from consent literature); Bloch–Jackson (2006), §3.2 [author draft](https://web.stanford.edu/~jacksonm/netequilibrium.pdf) | Classical costless mutual proposal model. Original book page not independently inspected. |
| Nash outcome iff multi-severance resistance, canonical profile | Gilles–Chakrabarti–Sarangi (2012), [article](https://www.sciencedirect.com/science/article/abs/pii/S0165489612000273); Gilles (2020), [survey](https://arxiv.org/abs/1910.11693) | Strong link deletion proofness is established. Canonical announcement bridge belongs to this literature, not our discovery. Published theorem numbering still to verify. |
| PS ∩ NS = PNS, empty always Nash; PS/NS separation | Bloch–Jackson (2006), author draft §3.2 p.5, §4.1 Remark 1 pp.7–8, Example 1 | Direct published conceptual overlap. Our smaller numerical example is a regression, not a new separation theorem. |
| Multi-severance inequality | Calvó-Armengol–İlkılıç (2009), [DOI](https://doi.org/10.1007/s00182-008-0140-7); [Oct 2004 WP 182](https://bse.eu/sites/default/files/working_paper_pdfs/182.pdf), Prop. 1 p.6, Def. 4 and Thm. 1 p.8 | Our additive equality and sufficient inequality are special cases of their alpha-convexity approach; do not claim their necessary/sufficient theorem, or proper equilibrium (requires more). Working-paper numbering not asserted for final article. |
| Nash [⊥,H], weak dominant [S,H], full-row pair refinement [L,H] | Myerson; Bloch–Jackson; Calvó-Armengol–İlkılıç; Gilles et al. | Direct derivations for additive link weights. Exact three interval presentation not located in reviewed sources. Full-row weak-Pareto deviations differ from PNS definition; prove equivalence only under additivity. |
| Larger coalition separation | Bloch–Jackson draft §4.1 n.12; Jackson–van den Nouweland, Strongly Stable Networks | Classical stronger refinement can be strict; our three-cycle is a checked illustrative instance, not a new general separation. |
| Future transfers | Bloch–Jackson (2007), [DOI](https://doi.org/10.1016/j.jet.2005.10.003) | Distinguish direct vs external subsidies, graph-contingent vs link-specific transfers, payments not to form a link. No transfer theorem yet. |

Bibliographic anchors:
- Jackson & Wolinsky, JET 71 (1996), 44–74, DOI 10.1006/jeth.1996.0108.
- Jackson & Watts, JET 106 (2002), 265–295.
- Bloch & Jackson, IJGT 34 (2006), 305–318.
- Chakrabarti & Gilles, Review of Economic Design 11 (2007), 13–52.
- Calvó-Armengol & İlkılıç, IJGT 38 (2009), 51–79.
- Gilles, Chakrabarti & Sarangi, Mathematical Social Sciences 64 (2012), 159–165.
- Gilles, Building social networks under consent: A survey, arXiv:1910.11693v2 (2020).

Primary-page checks: visually inspected Jackson–Wolinsky pp.48–51,
Bloch–Jackson author draft pp.5,7–8, Calvó-Armengol–İlkılıç 2004 WP pp.6,8.
Other citations were screened via abstracts/available excerpts; do not
attribute an exact proposition where final text was not checked.

## Lean source-level overlap and integration decisions

| Repository/revision and declaration | Semantic comparison | Action |
| --- | --- | --- |
| [Mathlib 56a0058 Operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Operations.lean) edge, edge_adj, edge_comm, sup_edge_of_adj, sdiff_edge | Same graph primitives | reuse directly |
| Mathlib same pin Basic/Finite/Maps/Metric: edgeSet, neighborFinset, degree, Equiv.simpleGraph, dist_eq_zero_iff_eq_or_not_reachable | exact carriers and useful lemmas | no graph wrappers or unguarded distances |
| [MathEconLib 6795adb Strategic.Basic](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/GameTheory/Strategic/Basic.lean), StrategicGame.isNash_iff, Strategy.le_iff | exact strategic primitives | instantiate; no parallel Nash |
| [MathEconLib Matching.Contracts.Basic](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Matching/Contracts/Basic.lean#L187-L295) Market.IndRational, Blocks, PairwiseStable, PairwiseStable.stable_of_substitutable | two-sided contracts/choice-based IR and singleton blocking, not arbitrary network graph payoffs; matching stable lattice is not graph inclusion interval | keep namespaces separate; possible later bridge with explicit tie choice, locality and incidence assumptions |
| [MathEconLib Quiver.Path.Potential](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/ForMathlib/Combinatorics/Quiver/Path/Potential.lean#L71-L158) HasNoNegativeCycle, hasNoNegativeCycle_iff_exists_potential | difference-constraint potentials for weighted quiver paths, converse assumes strong connectivity; not our strictly descending adjustment digraph | no duplicate generic path-potential framework; direct Nat descent sufficient |
| [EconCSLib 7cf3a05 PotentialGame](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/EconCSLib/GameTheory/StrategicGame/PotentialGame.lean#L43-L90) IsExactPotential, IsOrdinalPotential, IsExactPotential.maximizer_is_nash, IsOrdinalPotential.isNash_iff_localMax | individual strategy deviations, not single-edge bilateral addition; graph D is not a strategic ordinal potential in general | consult authors and coordinate only if generic strategic potentials become necessary; do not port now |
| [EconCSLib matching lattice](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/EconCSLib/MarketDesign/Matching/Lattice.lean), stableJoin/Meet | preference order over matchings, not arbitrary graph inclusion | no duplicate matching theorem |
| [hedonic-grouping](https://github.com/endremborza/hedonic-grouping) README | coalition partitions/ranked pairs; not arbitrary overlapping friendship edges | related but not interchangeable; proof files not audited |
| [alexfleetcommander/lean-proofs](https://github.com/alexfleetcommander/lean-proofs) README | price of anarchy and standard game theory; no matching formation theorem located | coordinate routing separately |

Code search executed against eight repositories: MathEconLib, danlyng/Econlib,
gametheoryinlean/EconCSLib, robertdkirkby/LeanEconomics, alexfleetcommander/lean-proofs,
endremborza/hedonic-grouping, nikhgarg/AppliedModelingLib, pingjuhsieh/Econlib-lean.
Queries: 'pairwise stable', 'network formation', 'IsPairwiseStable',
'connections model', 'potential game'. Positive hits primarily MathEconLib
matching and EconCSLib potential/matching; no exact formation theorem surfaced.
Connector search coverage/indexing may be incomplete, especially repositories
not installed/indexed; absence of a hit is not a repository-wide negative.
Public web search included Lean 4, Lean theorem prover, Isabelle, Coq, Mizar,
Palomar, OpenAI math, DeepMind formal-papers, and economic theorem names.
No direct proof match surfaced; not a full registry export, global code
search, or independent proof-assistant source audit.

## Design corrections and gates

1. Cite the classical named results above, not merely Jackson–Wolinsky.
2. Make the general Nash/multi-deletion bridge a faithful formalization of
   strong link deletion proofness. Use PNS for the established single-link
   creation condition; distinguish full-row two-agent deviations.
3. Keep D as an adjustment-relation ranking, not a strategic-game potential
   or a welfare function. The two-endpoint (2,-1) example refutes welfare
   monotonicity. The costless all-refuse Nash outcome does not imply strong Nash.
4. Preserve strict/weak tie conventions; no full classification or general
   novelty claim. A future proof of all named-graph thresholds with weak
   boundaries is a separate theorem from the strict-regime original.
5. Before any adaptation, check exact original formalizer, commit, declaration,
   license and collaboration/credit preferences per #447. Existing code
   inspection is not permission or an axiom audit.
6. First scope #475 remains unchanged pending design agreement. The added
   design documents and bounded JS checks are not Lean formalizations.
