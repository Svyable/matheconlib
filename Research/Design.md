## Proposal overview

What does it cost to make the buyer and seller use the same reporting scale?
I propose a finite bilateral trade example with two sharp communication bounds.
On the grid 0 through 100 with two bits each, the optimal worst-case loss
falls from 25 to 14 ticks when the reporting scales can differ.

## Mathematical and economic specification

The buyer values an indivisible object at b and the seller at s, both in
[0,n) on the integer grid. They simultaneously send deterministic messages
from an alphabet of size m ≥ 1. A deterministic decision rule sees only the
two messages. Welfare is b on trade and s otherwise. The benchmark is max(b,s).
Loss counts foregone surplus and inefficient trades. Transfers cancel when
the designer is included.

* Worst-case loss at most k is possible exactly when n ≤ (2m − 1)(k + 1).
* With identical encoders it is possible exactly when n ≤ m(k + 1).

For necessity sample values spaced k + 1 apart. On the diagonal, trade
requires a buyer message never seen at an earlier sample. Reusing one
would force trade when the seller has the higher value by more than k.
Refusal similarly requires a fresh seller message. The first point uses
both messages, so r sample points consume at least r + 1 tagged messages.
With common reports any collision makes opposite strict comparisons
indistinguishable.

For sufficiency put w = k + 1 and q = floor(value / w). Send floor(q / 2)
as buyer and ceil(q / 2) as seller. Trade when the buyer message x is at
least the seller message y. For common reports both send q. In either
construction only comparisons inside a block can go wrong.

The staggered rule admits critical prices. On trade the buyer pays 2yw
and the seller receives (2x + 1)w. Otherwise transfers vanish. Each assigned
message weakly dominates every deviation and gives nonnegative utility
relative to the endowment. The designer funds (2(x − y) + 1)w on trade.
There is no budget balance claim. The benchmark excludes interaction and
randomization.

## Foundations

For integration use MathEconLib.Mechanism with two agents, Fin m actions,
Bool outcome and signed real transfers. Mechanism.comap induces the direct
rule. Use the existing utility and IsDSIC interfaces for the strategic
corollary. Keep the counting argument independent of preferences.

## Proposed Lean interface

The standalone prototype in [Trade.lean](Trade.lean) proves Trade.feasible_iff,
Trade.common_iff, Trade.buyer_best and Trade.seller_best. Encoders are total
on naturals with the welfare guarantee restricted to the grid. For upstream,
restrict to Fin n and replace the local counting helper with
Fintype.card_le_of_injective. The proposed downstream theorem gives DSIC
for the induced direct mechanism under quasilinear preferences when the
capacity inequality holds. The prototype proves the underlying utility
inequalities in integer ticks. No existing declarations or pins change.

## Prior work and citations

Blumrosen, Nisan and Segal (2007), [Auctions with Severely Bounded
Communication](https://web.stanford.edu/~isegal/severe.pdf), Theorem 3.1,
studies expected welfare and priority games. Here the objective is worst-case
additive loss on an integer grid. The proof uses elementary counting.
No external Lean proof was imported.

## Novelty claims

None. The proposed contribution is the formal comparison of reporting rules.

## Alternatives and decisions

Would reviewers prefer an example under bilateral trade or a theorem on
two-bidder allocation with a separate endowment interpretation? The latter
uses the same comparison proof.

## JEL codes

D82, D44

## Implementation

Fork-only prototype developed with OpenAI Codex. From Research with the
repository's Lean 4.36.0 toolchain, run

```sh
lean -o Trade.olean Trade.lean
LEAN_PATH=. leanchecker -v Trade
```

The file prints dependencies for all four results and checks the 101-value
example. It is outside the library build pending design review.
