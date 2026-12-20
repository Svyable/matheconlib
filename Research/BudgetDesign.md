# Design: one bit per party suffices for deterministic bilateral trade without subsidies

## Proposal overview

Can a larger message space improve worst-case welfare once the designer cannot
subsidize trade? I propose a finite bilateral trade result in two parts.
First, a single binary posted-price mechanism weakly improves welfare at every
type pair. Second, this gives an exact bound on an equally spaced grid.

This would complement [#815](https://github.com/matheconlib/matheconlib/issues/815)
on price menus and [#824](https://github.com/matheconlib/matheconlib/issues/824)
on first-best gains. No prior, independence or integration is needed.

## Mathematical and economic specification

The seller initially owns one indivisible good. Buyer value b and seller cost s
are independently allowed to range over all n integer ticks from 0 to n−1.
Each sends one simultaneous deterministic message from an alphabet of size m ≥ 1.
The outcome is trade or no trade. At any message pair the buyer pays c and
the seller receives r. Relative utilities are b·trade − c and r − s·trade.
Transfers are unrestricted in sign, including on refusal.

Require dominant strategies against every opposing message, ex-post IR at every
prescribed profile and r ≤ c at every message pair. Total welfare including
the designer is b on trade and s otherwise. Loss is max(b,s) minus welfare.

**Main result.** For any such mechanism there is a single price p such that
every realized trade has s ≤ p ≤ b. Trading exactly when both accept p
weakly increases total welfare pointwise and balances the budget exactly.
This need not preserve individual utilities or the original payments.

**Proof.** Suppose (b,s) and (d,t) trade. At (d,s), if trade occurs,
buyer dominance bounds its charge above by the charge at (b,s), at most b.
Seller dominance bounds its receipt below by the receipt at (d,t), at least t.
No deficit implies t ≤ b. If (d,s) refuses, IR and no deficit force zero
transfers there. The buyer can mimic b, so d ≤ c(b,s) ≤ b, and IR with
no deficit at (d,t) implies t ≤ d. Thus every trading seller cost is at
most every trading buyer value. Take the largest such cost, or zero if
there is no trade.

**Sharp corollary.** For integer k ≥ 0, loss at most k is achievable under
either no deficit or exact balance iff

* m = 1 and n ≤ k + 1, or
* m ≥ 2 and n ≤ 2k + 3.

Indeed, a larger grid forces trades at (k+1,0) and (2k+3,k+2), contradicting
the comparison. Price k+1 with acceptance at equality attains the bound.
If only one message is available, always refuse. The minimum losses are
max(0,n−1) and floor(max(0,n−2)/2) respectively.

## Foundations

Use two agents, types Fin n, actions Fin m, Bool outcome and the existing
Mechanism with real transfers (−c,r). Use QuasilinearEnvironment.ofPrivate
with values relative to no trade. Test the message strategies with
Mechanism.IsDSICWith via isDSICWith_iff. Use IsExPostIR on Mechanism.comap
and IsNoDeficit or IsBudgetBalanced on the original mechanism. Restricting
dominance to the image of the report maps would lose off-path deviations.

## Proposed Lean interface

I suggest a small bilateral trade module downstream of the existing mechanism
core. Proposed public results are a cross-profile comparison, existence of
a welfare-dominating binary price, and the two feasibility equivalences.
The downstream example needs only n = 101 and m ≥ 2. No changes to existing
core declarations or stability pins are proposed.

The [standalone proof](https://github.com/Svyable/matheconlib/blob/deb748618a73aba533dd7a76d3bf27251966433b/Research/Budget.lean)
uses Trade.Budget.Valid.cross, Valid.cover, Valid.dominated, post_valid,
possible_iff, balanced_iff and frontier. Its Currency record isolates order
and subtraction lemmas and is instantiated for integers. For integration,
specialize to real transfers and use the existing mechanism interfaces.
The local Protocol and Currency records would stay in the prototype.

## Examples and applications

For values 0 through 100, price 50 gives worst-case loss 49. A loss bound
of 48 forces both (49,0) and (99,50) to trade, which is impossible. The
one-message optimum is 100. On three values an exact implementation is
possible with price 1. Adding a fourth value makes zero loss impossible.

## Prior work and citations

* Hagerty and Rogerson (1987), [Robust trading mechanisms](https://doi.org/10.1016/0022-0531(87)90104-9),
  Theorem 1, is the classical dominant-strategy and ex-post participation
  benchmark. Here the buyer and seller payments can differ. We need only
  containment of deterministic trade regions.
* Kang and Vondrák, [Fixed-Price Approximations to Optimal Efficiency in Bilateral Trade](https://theory.stanford.edu/~jvondrak/data/Fixed-price-bilateral.pdf),
  §5.3, Theorem 4, also consider no deficit, with a distributional welfare objective.
* Schwartz and Wen (2018), [Robust trading mechanisms with budget surplus and partial trade](https://doi.org/10.1007/s40505-018-0138-7),
  give an important scope boundary. The binary proof does not cover partial
  allocations or lotteries.
* Blumrosen, Nisan and Segal (2007), [Auctions with Severely Bounded Communication](https://web.stanford.edu/~isegal/severe.pdf),
  Theorem 3.1, motivates the message restriction. The welfare objective here
  is worst-case additive loss with a hard budget constraint.

## Novelty claims

No priority claim. I did not locate this exact finite-grid formula in the
sources checked. The proposed contribution is a checked finite formulation
and a short proof of pointwise welfare dominance under weak budget balance.

## Alternatives and decisions

Would reviewers prefer the posted-price dominance result as the first PR,
with grid arithmetic in a separate example? I favor that split because
dominance has no dependence on a particular loss tolerance.

## JEL codes

D82, D47

## Implementation

I developed the fork prototype with OpenAI Codex. It imports the earlier
communication proof for the single-message bound. The check script compiles
both files, replays both modules and audits the axioms of eleven declarations.
I can port the comparison and dominance proofs after agreement on the interface.
