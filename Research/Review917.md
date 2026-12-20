# Review of the real-transfer port for [#917](https://github.com/matheconlib/matheconlib/issues/917)

The proof in TradeReal.lean imports MathEconLib directly. It has no dependency on the
standalone Currency, Protocol or counting lemmas. TradeRealTest.lean checks the public
conclusion as a consumer.

## Economic contract

* The type grid is finite. The charge and receipt are signed real numbers. The designer
  can keep a surplus. The upper bound uses a single real transfer price in integer ticks.
* Dominance quantifies over the original message profiles via IsDSICWith. The proof of
  dsic_comap explicitly commutes a unilateral update through the reporting strategy.
  Ex-post participation applies at intended play. The budget constraint holds at every
  message pair, including unused messages.
* The environment normalizes the initial endowment to zero. Its totalValue is b−s
  on trade and zero on refusal. Adding s to both alternatives recovers final welfare.
  LossLE compares both outcomes at each true profile. The loss_iff proof independently
  reduces that comparison to integer inequalities.
* In cross, the crossed refusal case uses IR and the budget inequality to bound the
  refusing buyer's utility by zero. The proof allows arbitrary off-trade transfers at
  the outset. It makes no fixed-price assumption on the input.
* In dominated, the price precedes the universal type quantifier. A trade by the
  original mechanism implies acceptance at that price by both parties. Any additional
  trade has nonnegative gains. This comparison concerns total welfare alone.

## Boundary and scope checks

The tests cover empty and singleton grids, the change from three to four types,
one message, the 101-type lower and upper bounds, acceptance at equality and a
rejected unused message. The proofs assume a deterministic, indivisible allocation
and the full product grid. They make no assertion about lotteries, partial trade,
individual payoff dominance, or Bayesian constraints.

The real-valued port is staged under Research pending design review. The targeted
workflow builds the pinned core dependencies and replays the two new modules.
It does not run the full upstream build or register new library API pins.
