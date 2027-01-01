# What does it cost to insist on a feasible slope?

Take the four settings 0, 1, 2, 3. Every response has absolute error at most 1,
except for one response that may be arbitrarily wrong. The intercept is unknown.

The record **(−4, 0, 0, −4)** admits exactly two slopes, **−2 and 2**.
The line with slope 2 and intercept −3 discards the last observation. The line with
slope −2 and intercept 3 discards the first. Since one of the two disjoint pairs
(0, 1) and (2, 3) survives, every fit has slope at least 2 or at most −2.
The uniform diameter bound then forces equality.

Reporting zero guarantees error at most 2 on that record. Requiring the reported
slope to fit forces error 4 in the worst case. The same two radii are optimal over
**all** records at this fixed design. This realizes the universal factor-two bound
for selecting a feasible real target. The gap does not require a poor design.

## Fixed designs and unrestricted scalar reports

Choose n settings in [0,L] before observing the responses, allowing replication.
Let x be exact. Outside an unknown set U of at most k indices, require

    |yᵢ − (b + xᵢ u)| ≤ eᵢ.

The intercept b is unrestricted. A report is a single function of y with the
design and error bounds fixed. The guarantee is uniform and deterministic.
There is no data distribution or measurability requirement. When every eᵢ = ε > 0
and L > 0, the optimal worst-case absolute slope error over all designs and reports is

    2 ε q / L,    m = n − 2k − 1,    q = floor((n − 1)/m),    n ≥ 2k + 2.

With fewer observations no finite error can be guaranteed for unbounded slopes,
even with error-free inliers. An optimal schedule is xᵢ = floor(i/m) L/q, starting
with i = 0. It attains the clean radius 2 ε/L precisely when n ≥ 4k + 2.

| n | k | Settings in units of L | Radius in units of ε/L |
|---|---|---|---|
| 4 | 1 | 0, 1/3, 2/3, 1 | 6 |
| 5 | 1 | 0, 0, 1/2, 1/2, 1 | 4 |
| 6 | 1 | 0, 0, 0, 1, 1, 1 | 2 |
| 8 | 2 | 0, 0, 0, 1/2, 1/2, 1/2, 1 | 4 |

## Why the constants are sharp

1. For each candidate outlier set, intersect the inlier intervals for the intercept.
   Comparing every lower endpoint with every upper endpoint eliminates the intercept.
2. Two explanations may discard different records. On their shared inliers, slopes u
   and v can generate a common record exactly when every ordered pair satisfies
   (u − v)(xⱼ − xᵢ) ≤ 2(eᵢ + eⱼ). For sufficiency, choose the relative intercept
   by interval intersection, take midpoints on shared inliers and use the one required
   line on records constrained by just one explanation.
3. At radius R ≥ 0, all compatible slopes must fit in an interval of length 2R.
   Their radius-R acceptance intervals then intersect, including for disconnected
   sets of compatible slopes. Thus an unrestricted rule exists iff for **every**
   two discard sets there remains a pair xᵢ < xⱼ with eᵢ + eⱼ ≤ R(xⱼ − xᵢ).
   A failed test permits a strictly larger indistinguishable slope gap by finiteness.
4. For equal errors this asks for a surviving distance w = 2ε/R.
   Each staircase level contains at most m points and at least m+1 survive.
   Conversely, if q w > L, the q half-open bins of width w cover the design.
   Since q m ≤ n−1, one bin contains m+1 settings. Its complement can be split
   between two discard sets. No pair in that bin reaches distance w.

## Two clients of the same proof

- [Demand.lean](Demand.md) uses MathEconLib's native identifiedSet. The signed marginal
  demand response has unrestricted sign. A report may cover slopes in different
  feasible components without itself being a feasible slope. Structural demand,
  endogenous prices and causal identification require additional assumptions.
- [Film.lean](Film.md) uses FormalChem's resistiveFlux and resistiveTotal. The target is
  conductance, with known positive gas and liquid conductances and Henry slope,
  known bulk driving forces, nonnegative unknown interface resistance, and one
  common additive instrument offset. The admissible conductance range is (0,C],
  where C is the reciprocal of total resistance at zero interface resistance.
  Precision R is feasible iff C ≤ 2R or every two exceptional sets leave the
  stated contrast. The first case permits reporting C/2 without using the data.
  The result gives no uniform absolute error bound on resistance near zero conductance.

## Reproduction

The [four core modules](../../MathEconLibExamples/RobustSlope) build with the fork's
ordinary examples. Selection.lean formalizes the four-reading obstruction.
The two clients are executable Markdown because neither client's native imports
are available at the fork's base revision. The dedicated workflow extracts their
Lean blocks verbatim, checks for proof holes, and compiles each with its own imports.
Each client uses its own
pinned dependencies and imports the same recovery source. No fork of a probability
library, new axiom, or transitive import between the two scientific libraries is needed.

Run these commands from `research/robust-slope` in the fork.
Use a clean checkout of each indicated revision with elan and Python 3. The replay
script installs the locked dependencies through Lake, builds the named upstream
target, compiles into a temporary directory, audits named declarations, and runs
Lean's kernel replay of the added modules against their imports.

```sh
work=$(mktemp -d)
git clone https://github.com/matheconlib/matheconlib.git "$work/econ"
git -C "$work/econ" checkout --detach 830ae6b911fd687c33b2ab08622a62d09da98cd5
bash replay.sh econ "$work/econ"
git clone https://github.com/FormalChem/FormalChem.git "$work/chemistry"
git -C "$work/chemistry" checkout --detach 0f47d9e3f78fde66016814cc2162f1d185449d44
bash replay.sh chem "$work/chemistry"
```

- Economics uses Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Chemistry uses Lean 4.37.1, Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
  and Chemlib 2ffd31331d6537e9400c9fcba73ebf379c160084.
- Run `python3 slope.py` for the four-response example and interval tests.
  Run `python3 check_design.py` for exhaustive small-grid checks. These are
  independent finite controls. The Python implementation is not formally verified.

## Related work and scope

L. Pronzato and É. Walter, [Robustness to Outliers of Bounded-Error Estimators and
Consequences on Experiment Design](https://doi.org/10.1007/978-1-4757-9545-5_13),
study breakdown and experiment design for bounded errors. Y. Mo and R. M. Murray,
[Multi-dimensional state estimation in adversarial environment](https://yilinmo.github.io/public/papers/ccc-15.pdf),
use a two-deletion observability condition for a vector problem with a different
noise constraint. Those works provide context. No claim of historical priority is made.

Prepared for Sven Hardy Benson (Svyable) with OpenAI Codex assistance.
The upstream libraries are separate Apache-2.0 projects. See [LICENSE](../../LICENSE).
