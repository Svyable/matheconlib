# Post or cross? An exact shared-regime execution certificate

This fork-only research draft considers posting a limit order for up to two
fill windows versus crossing immediately. Conditional fill probabilities
p(x), q(x) are affine in the **same** fixed but unknown regime x in [0,1].
Payoffs on early fill, late fill and terminal fallback are relative to a
fixed crossing benchmark. The second-window probability is conditional on
no first-window fill; no independence premise is required.

For a required execution margin m, use crossing value plus m as the benchmark.
The payoff gap is the quadratic

    g(x) = a (1-x)^2 + 2 b x (1-x) + c x^2,

where a,c are endpoint gaps and b is the average gap at the two row-spliced
corners. This is not an endpoint result about the discount factor (#624),
or a contraction/occupancy bound (#77), or a score-regret bound (#81).

**Exact test:** posting weakly dominates throughout if and only if

    a >= 0, c >= 0, and (b >= 0 or b² <= a*c).

Test the negated gap to certify crossing. Otherwise the tool returns a
concrete regime in which each decision fails. The proof uses x=t/(1+t)
to find the negative witness when the middle coefficient fails, and a
square completion to certify the inequality.

## Run the synthetic demonstration

    python3 execution_certificate.py
    python3 -O -m unittest -v

- A late-fill adverse-selection cost L is affordable exactly when L ≤ 1/2 in
  the example. At the boundary, the common-regime worst case ties at 1/2.
  Row-wise splicing falsely rules out posting with a gap of −3/8.
- At L=5/2, both endpoint gaps equal +1/8 but the midpoint gap is −1/2.
  The exact diagnostic returns a losing interior regime for posting and a
  winning endpoint for posting, so neither decision dominates throughout.
- The Python suite checks all 1,331 integer coefficient triples from
  [−5,5]^3 against an independent exact-vertex implementation and replays
  243 payoff-to-polynomial evaluations. The script uses rational arithmetic
  and rejects floating-point inputs. It is an implementation of the formulas,
  not code extracted from Lean.

## Mathematical and empirical scope

The fork-only Lean module is `Research.SharedRegimeExecution` (run
`lake build +Research.SharedRegimeExecution` from the repository root).

The Lean file checks the exact two-window equivalence, explicit interior
counterexample formula, and both synthetic failure modes. This certificate
does not establish calibration, realized execution quality, an optimal
adaptive policy, or an arbitrary-horizon theorem. No trading or live data
is involved. Conditional fill rates and payoff inputs are model assumptions;
a short-horizon deployment would need defensible estimates and a separately
validated uncertainty set.
