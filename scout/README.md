# Scout: record-moving targets (scratch, not for upstream)

Working files for a search for open quantitative bounds in economic theory and algorithmic game theory
that a computation could move. Candidate list with sources: CANDIDATES.md.

## 1. Random-offerer mechanism (bilateral trade): no move
Record: FB/RO > 2.172768523084520 (Jo 2026, arXiv 2607.13959).
- `random-offerer/param2.py` reproduces Jo's value to 15 digits (Gauss-Legendre, geometric panels).
- `random-offerer/ro.py`: exact ratio for a discrete seller against the truncated equal-revenue buyer,
  valid for every eps below the smallest seller atom (no limit).
- Enlarging Jo's family (A(y) = a + polynomial of degree up to 7; piecewise-linear A over 1500 log-units):
  gains below 1e-7, and the fine re-evaluation is below Jo. Large apparent gains were quadrature
  artifacts at near-atoms, caught by the exact discrete evaluator.
- Note: the middle seller region G = (1-z)/(1-s) is the largest CDF that keeps buyer offers at x, so it is forced.
Verdict: within the equal-revenue-buyer reduction, Jo's family looks locally optimal.

## 2. MMS impossibility constants: no move
Records: 20/21 (4 agents, 11 goods; arXiv 2609.15085), 39/40 for 3 agents (arXiv 2104.04977).
- `mms/c/ev.c`: exact max-min allocation value for 3 or 4 agents (subset DP, 3^m), reproduces 20 vs MMS 21 and 39 vs MMS 40.
- `mms/sa.py`: annealing over integer valuations with every agent's MMS partition pinned at value T (so MMS = T exactly),
  started from the published instances (scaled), with 11-12 goods (4 agents) and 10-11 goods (3 agents).
- `mms/seqlp.py`: exact local step. From an instance, take the agent-bundle pairs valued at or below the current
  max-min value f, shrink them to a minimal set that still blocks every allocation (C check, `mms/c/blk.c`), then solve
  the LP "minimise rho with those pairs <= rho and every pinned MMS bundle = 1". Any LP solution is a valid instance
  with max-min <= rho, so the step can only improve.
- Result: on both published instances the LP returns exactly 20/21 and 39/40 for every random minimal blocking set.
  They are locally optimal for their partitions and blocking structure; perturbing values alone cannot beat them.
- Annealing (integer moves and partition swaps, T scaled x20), random-restart LP descent from random 2-, 3- and 4-type
  instances (3 agents/10 items, 4 agents/11-12 items, thousands of restarts) and partition-swap hops from the 20/21
  instance: none got below 1.0, 20/21 or 39/40.
Verdict: a move here needs a new combinatorial design (as in the paper's code-based construction), not local search.
