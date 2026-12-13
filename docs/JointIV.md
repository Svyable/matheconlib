# Joint sensitivity of a binary complier effect

A randomized instrument selects one of two columns from each person's response profile.
Write the profile as `D₀D₁ / Y₀₀Y₀₁ / Y₁₀Y₁₁`, with outcome indices ordered by treatment,
then instrument. The same distribution on these 64 profiles must reproduce both observed
tables. The target holds the instrument at zero,

$$
\tau_C=E[Y(1,0)-Y(0,0)\mid D(0)=0,D(1)=1].
$$

The defier share is at most $F$. The direct-effect restriction has two versions.

* **Share** bounds the fraction with $Y(d,1)\ne Y(d,0)$ for some $d$ by $\delta$.
* **Mean** bounds $|E[Y(D(1),1)-Y(D(1),0)]|$ by $\delta$. Opposite changes may cancel.

## What determines the bounds

Let $s$ be the first stage and $r$ the reduced form. With actual defier share $f$, complier
mass is $s+f$. Removing the signed direct effect from $r$ leaves the complier contribution
minus the defier contribution. The latter has absolute value at most $f$. Since
$|\tau_C|\le 1$, replacing $f$ by its cap yields the outer interval

$$
\left[\frac{r-F-\delta}{s+F},\ \frac{r+F+\delta}{s+F}\right].
$$

The same defiers enter both numerator and denominator. This interval is sharp under
the following sufficient conditions in [the twelve-row construction](../MathEconLibExamples/Econometrics/JointIVWitnesses.lean).

| Conditional cell | Instrument 0 | Instrument 1 |
| --- | --- | --- |
| Treated success | $a$ | $a+v$ |
| Treated failure | $p-a$ | $p+s-a-v$ |
| Untreated success | $b+w$ | $b$ |
| Untreated failure | $1-p-b-w$ | $1-p-s-b$ |

Here $r=v-w$. Require $s>0$, nonnegative caps, $F\le\min(a,p-a,b,1-p-s-b)$,
$\delta\le v\le s-\delta$ and $0\le w\le s-\delta$.
The theorem `closed_form` works for either direct-effect restriction.

For arbitrary tables, [`identified_eq_interval`](../MathEconLibExamples/Econometrics/JointIV.lean)
gives a finite formula. Start with 64 point masses. For each moment inequality, keep
surviving laws and mix every strictly feasible and violating pair at the boundary.
[The proof](../MathEconLibExamples/Econometrics/FiniteMomentBounds.lean) shows that these
operations preserve all linear bounds. Drop laws without compliers and take the smallest
and largest remaining conditional effects. An empty set means no compatible law has
positive complier mass. This construction can grow very large. The examples below
use explicit witnesses and avoid enumerating the full set.

## An eight-person check

Take $(p,s,a,v,b,w)=(2,4,1,2,1,1)/8$. Both observed columns have denominator eight.
The Wald ratio is $1/4$. Setting each cap to $1/8$ gives two endpoint populations.

| Response profile | Lower count | Upper count |
| --- | ---: | ---: |
| 11 / 00 / 11 | 1 | 0 |
| 11 / 00 / 00 | 0 | 1 |
| 00 / 11 / 00 | 0 | 1 |
| 00 / 00 / 00 | 1 | 0 |
| 10 / 00 / 11 | 0 | 1 |
| 10 / 11 / 00 | 1 | 0 |
| 01 / 11 / 11 | 1 | 1 |
| 01 / 00 / 11 | 0 | 2 |
| 01 / 11 / 00 | 1 | 0 |
| 01 / 00 / 00 | 2 | 1 |
| 01 / 00 / 01 | 1 | 0 |
| 01 / 00 / 10 | 0 | 1 |

Both populations have five compliers and one defier. The complier gains sum to $-1$
and $3$. The [Lean regressions](../MathEconLibTest/Econometrics/JointIV.lean) give
$[0,2/5]$ with defiers alone, $[0,1/2]$ with direct effects alone, and $[-1/5,3/5]$
jointly. Adding the separate endpoint movements from $1/4$ gives $[-1/4,13/20]$,
whose two endpoints are impossible.

The table $(2,4,0,1,0,0)/8$ has identical $s$ and $r$. Zero untreated successes in
arm zero force every complier's baseline untreated outcome to be zero almost surely.
This compatible table excludes the first table's negative endpoint.

## Replay

```sh
lake build MathEconLibTest.Econometrics.JointIV
```

The construction uses the finite distribution API and the existing binary instrument
group means. It does not import the pending LATE draft. The source files give the
econometric references. This is a population identification result without sampling
uncertainty or a claim of priority.
