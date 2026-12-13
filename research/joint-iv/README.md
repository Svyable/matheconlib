# Simultaneous violations in a binary instrument model

One finite distribution describes the same population in both instrument arms.
A response type is the six-bit string `D0 D1 Y00 Y01 Y10 Y11` with the first
outcome index denoting the instrument. Each arm observes the corresponding
treatment and its associated outcome. We target the mean of `Y01 - Y00` among
compliers. This holds the instrument at zero. Each arm's four entries are joint
probabilities of treatment and outcome conditional on the instrument.

The defier cap is δ. The direct-effect cap ε limits the share with **any**
change at fixed treatment, counting a person just once. An average signed effect
would allow cancellations. These restrictions answer different questions.

The [finite LATE draft](https://github.com/matheconlib/matheconlib/pull/418)
uses outcomes indexed only by treatment. Here the extra index makes a direct
effect possible. The response-function approach follows the finite latent-type
formulation in Balke and Pearl, *Bounds on Treatment Effects From Studies With
Imperfect Compliance* (1997). The sensitivity set and target are specified here.

## Worked table

| Instrument | D0 Y0 | D0 Y1 | D1 Y0 | D1 Y1 |
|---|---:|---:|---:|---:|
| 0 | 8/20 | 6/20 | 3/20 | 3/20 |
| 1 | 3/20 | 3/20 | 6/20 | 8/20 |

| Defier cap | Direct cap | Sharp interval |
|---:|---:|---:|
| 0 | 0 | [1/4, 1/4] |
| 1/10 | 0 | [0, 2/5] |
| 0 | 1/20 | [1/8, 3/8] |
| 1/10 | 1/20 | [−1/10, 1/2] |

Adding the last two one-at-a-time changes to the baseline would give
[−1/8, 21/40]. With both violations, the additional compliers in the
denominator matter. In twentieths, a defier count d gives 8+d compliers,
and complier gain lies between 2−d−1 and 2+d+1. Both extremes occur at d=2.
The Lean file spells out the two twenty-person populations. The function
`cells` checks all eight entries. Mixing the populations preserves those entries,
both budgets and complier mass.

## General exact solver

Write p for a latent distribution, C for its complier mass, and x=p/C.
Positive first stage guarantees C>0. The objective is now linear in x.

1. Require x≥0 and the sum of x over compliers to be one.
2. For each of three cells in each arm, take the inner product of x with
   the cell indicator minus its observed probability and set it to zero.
   The fourth cell follows by normalization.
3. Use the same centered constraints with a nonnegative slack for the defier
   and direct-effect caps.
4. Maximize each sign of the complier gain. Return x divided by its sum.
   For each endpoint the verifier checks all cells, both caps, the ratio,
   and a dual bound over all 64 types plus both slack columns.

In standard form Ax=b, x≥0, b has a single terminal 1. A dual vector y
satisfying Aᵀy≥g gives gᵀx≤yᵀb. Equality at the returned population proves
sharpness. Mixtures of feasible populations span the interval since their
complier masses stay positive. The general solver uses rational arithmetic.
The general simplex implementation is outside the Lean proof.

For a check on the role of the full table, change the rows to (14,0,6,0)/20
and (4,2,14,0)/20. The first stage and reduced form stay fixed. With the
same positive caps the sharp interval shrinks to [0,1/10].

## Replay

```sh
lake build MathEconLibExamples.Econometrics.JointIVBounds
python3 -B research/joint-iv/sharp.py
python3 -B -m unittest discover -s research/joint-iv
```

Call `interval(arms, delta, epsilon)` with integers, decimal strings or fractions.
The two returned records carry the objective, a sparse population and the nine
dual coefficients. The first six price the observed cells in arm order, the
next two price the budgets, and the last prices the normalization.
