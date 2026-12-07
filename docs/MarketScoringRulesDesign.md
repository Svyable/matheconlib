# Package 38: market scoring rules — proof obligations and regression cases

Status: design companion to upstream [#483](https://github.com/matheconlib/matheconlib/issues/483), [#397 package 38](https://github.com/matheconlib/matheconlib/issues/397), and [#354](https://github.com/matheconlib/matheconlib/issues/354). This is not a Lean implementation. Do not introduce a second scoring-rule carrier or merge a foundational API before design agreement.

## Minimal theorem set

Use the proposed `ScoringRule D` on admissible probability laws and the integrability guard from #354. Denote expected score by E(p,q), regret by D(p,q)=E(p,p)-E(p,q), and incremental settlement by pay(r,q,y)=S(q,y)-S(r,y). Fix the trader's belief p and incumbent r independently of the submitted q.

1. Integrability: pay(r,q,·) is integrable under p by subtraction of the two integrable scores.
2. Expected settlement: integral_sub yields E(p,q)-E(p,r).
3. **Exact incentive gap:** expected settlement = D(p,r)-D(p,q). This is an algebraic identity under the integrability assumption, not propriety. Subtracting the expected payment of q from that of p gives exactly D(p,q). Under propriety this is nonnegative; strict propriety gives strict inequality for q ≠ p. At q=r the expected and realized payment are zero.
4. Telescoping: for reports u : ℕ → D and n : ℕ, the sum over Finset.range n of pay(u t,u (t+1),y) equals S(u n,y)-S(u 0,y). Proof by induction on n, using Finset.sum_range_succ and additive cancellation. Only the first n+1 reports matter. n=0 is included.
5. Outcome-wise net subsidy: if every S(q,y) ≤ B(y), the preceding total is ≤ B(y)-S(u 0,y). No expectation, propriety, or integrability is needed for the pointwise telescoping/bound. If a uniform scalar bound K holds for every y, it is also a bound on the realized net payout. Do not confuse gross payouts, margin, or individual trader exposure with net payout.
6. Optional later sharpening: for a finite outcome space and an attainable maximizing report at each y, the least outcome-independent bound is max_y (B(y)-S(r,y)) when B(y)=max_q S(q,y). Attainability matters for sharpness; no need for an abstract supremum API in the initial PR.

## Concrete Brier contracts

Binary event with q = probability of outcome true. Under the roadmap normalization:

- S(q,true) = 1 - 2(1-q)^2
- S(q,false) = 1 - 2q^2
- E(p,q) = 1 - 2[p(1-p)+(p-q)^2]
- D(p,q) = 2(p-q)^2

Hence expected incremental payment is 2[(p-r)^2-(p-q)^2]. For r=2/5, p=7/10:

| q | true settlement | false settlement | expected at p |
| --- | ---: | ---: | ---: |
| 2/5 | 0 | 0 | 0 |
| 3/5 | 2/5 | -2/5 | 4/25 |
| 7/10 | 27/50 | -33/50 | 9/50 |
| 9/10 | 7/10 | -13/10 | 1/10 |
| 1 | 18/25 | -42/25 | 0 |

For the 2/5 → 7/10 → 3/5 path, the second update pays -7/50 on true, +13/50 on false. The combined payouts are +2/5 and -2/5, matching the direct update. Note that q=1 ties doing nothing in expected payment at p=7/10, but does not tie truthful reporting.

Since S(q,y)≤1, from arbitrary initial r∈[0,1] the sharp net bound is max(2r², 2(1-r)²): a final certain correct forecast attains the relevant bound. Uniform r=1/2 gives the minimax initialization and sharp subsidy 1/2. A positive monetary multiplier b scales every payment, incentive gap, and subsidy bound by b. No claim about LMSR follows.

## Lean integration plan (provisional, not elaborated)

- After #354 agreement, use the actual `ScoringRule.expectedScore`, `regret`, `IsProper`, `IsStrictlyProper` names and integrability projections. The exact binder names and import should follow the merged foundation, not this note.
- Algebraic payment/telescoping lemmas can take a real-valued score without propriety; expected comparisons use the pairwise guard. Avoid unnecessary market structures and arbitrary history types.
- The finite worked example should use package 3's Brier theorem, `FinDist.expect_eq_integral`, `FinDist.integrable_toMeasure`, and the simplex measure bridge in `Probability/FinDist/Measure.lean`. Use exact rational values and `norm_num`/ `ring` for regression cases when suitable; exercise named theorems rather than only evaluating a duplicated formula.
- Pin literal expected settlement, regret identity, strict uniqueness, n=0 telescoping, and the bound direction in the scoring-rule tests. Include the binary example as a checked application after the foundations and Brier API exist. No changes to existing API pins.
- Verify import regeneration, `lake build`, and proof integrity on the real target revision. The design note itself has not been Lean-checked.

## Economic scope

Risk-neutral trader, isolated trade, fixed outcome law across reports, unrestricted admissible reports, and exact settlement. Budget-constrained or risk-averse traders, repeated strategic interactions, fees, endogenous outcomes, and LMSR/cost-function duality are excluded. The expected payment is not a guaranteed realized profit.

Reference: Robin Hanson (2003), *Combinatorial Information Market Design*, Information Systems Frontiers 5, 107–119, [paper](https://mason.gmu.edu/~rhanson/combobet.pdf). This note follows the theorem scope of upstream package 38; it is not a formalization of the entire paper.
