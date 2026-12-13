# Scout: record-moving targets (Dec 13, 2026)

Ranked by realistic odds of a mechanically checkable move.

1. Random-offerer mechanism, bilateral trade. 1/pi <= rho_RO < 0.460242 (Jo, Jul 2026, https://arxiv.org/pdf/2607.13959).
   Upper side moved twice in 2026: Cai et al. 2.0749 (AI evolutionary search) -> Jo 2.172768523 (5-parameter seller family vs equal-revenue buyer).
   Method: optimize the seller CDF freely (piecewise, hundreds of atoms) against the equal-revenue buyer; for a discrete seller the ratio
   is exactly 2F/(S+B) for every eps below the smallest seller atom (no limit needed); certify with interval arithmetic.
   Odds: ~40% small move, <10% big move.
2. MMS impossibility constants. Goods alpha <= 20/21, chores beta >= 31/30 (4 agents, 11 items; https://arxiv.org/html/2609.15085, Sep 2026).
   Method: lazy MILP over valuations (4 agents, 12 items), exact integer check over all 4^12 allocations. Odds 15-20%.
3. MMS for exactly 3 agents: 39/40 (Feige-Sapir-Tauber, https://arxiv.org/abs/2104.04977), worst possible for 9 items; 10-11 items. Odds ~10%.
4. Order-selection prophet inequality: algorithm 0.7258 vs hardness 0.7451 (IID only) (https://arxiv.org/html/2304.04024v6).
   Non-IID instance with best order < 0.7451 would be new; exact DP for small n. Odds ~5%.
5. Prophet secretary hardness 0.7235 vs 0.6724 (same source). Odds ~3%.
6. Complete EFX, 4 additive agents, 10 goods (frontier m <= 9 by SMT, unrefereed: https://arxiv.org/pdf/2608.08590).
   Extending ~20% but heavy compute; counterexample <1%. General EFX refuted Dec 2026 with non-additive valuations
   (https://quantamagazine.org/with-a-counterexample-mathematicians-show-that-its-an-unfair-world-20261202).

Closed, not a target: second-best bilateral trade is exactly 1/2 efficient (https://arxiv.org/pdf/2606.03849).
