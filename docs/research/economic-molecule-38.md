# Molecule 38 — Leontief × Birkhoff (held source)

Status: **unverified candidate**. Static inverse price diagnostic plus actual
homogeneous normalized interindustry price dynamics with a supplied positive
fixed ray. The original card's iterative component is now addressed in source;
no Lean receipt or board count until both source and tests pass.

Official MEL base: `9c7e56b7468dcde6736b49f83b382cf6d8b6bf5e`;
merged BirkhoffHopf (#996, Feng Lin), source blob
`e5ba19f91c6ba86d5cf1380acdd82213f7c16edb`.
Native sector price equation in open MEL #1455 at
`c708cc1c96c55914ae487146c8504eb01f409634`, prospective consumer only;
no imports from this or #1410, #1418, #2050.

The classical Leontief balance on row vectors is p = pA + c.
Write L=(I−A)^−1 and r(p)=p−pA. For I−A a unit, p=r(p)L.
A positive L, positive r(p), positive c and cross-ratio parameter q≥1 for
L transpose give d_H(p,cL)≤(q−1)/(q+1)·d_H(r(p),c),
by the merged finite-matrix Birkhoff–Hopf inequality in log coordinates.
The implied-charge residual vanishes precisely when p is a positive scalar
multiple of cL. Independent positive currency scalars cancel. Normalizing either
vector to the price of any commodity yields the same bound on coordinate
log-ratio errors. This assumes a static positive inverse update, not that
an affine update with fixed costs is homogeneous.

Rational control: A is the 2×2 matrix with all entries 1/4;
L has diagonal 3/2, off diagonal 1/2; q=3 gives contraction 1/2.
With c=(1,1) and r=(4,1), target p=(2,2) and candidate p=(13/2,7/2).
The relative price ratio is 13/7; its square 169/49 is below 4.
No sharp coefficient claim is made in Lean pending verified proof.
Independent 20⁴ = 160,000 pairs of positive integer charge vectors tested
the exact squared-ratio inequality in this model: 158,640 strict and
1,360 equal, no violations. Not a substitute for Lean verification.

Negative controls: p=(1,4) gives first implied cost −1/4; A=0 leaves
every price unchanged and cannot admit a finite positive cross-ratio bound.
Thus positivity of candidate prices alone is insufficient.

## Homogeneous normalized feedback extension

For a strictly positive technology A and positive p, let
T_k(p)=(pA)/(pA)_k. This is a purely intermediate-input feedback, not the
affine recursion p ↦ pA+c for fixed c. The feedback preserves positivity,
normalizes the selected coordinate to one, and is invariant under rescaling
p by a strictly positive scalar. The native Birkhoff-Hopf theorem gives
d_H(T_k(p),T_k(s)) ≤ κ d_H(p,s), κ=(q−1)/(q+1) for
CrossRatioBound A transpose q. Given a positive fixed reference s, the actual
recursive priceOrbit satisfies d_H(p_N,s) ≤ κ^N d_H(p_0,s);
coordinatewise normalized log errors obey the same bound.
A positive eigenray normalized at k suffices for the supplied fixed reference,
without assuming or proving general Perron eigenpair existence.

This is an economic application to actual price updates and repeated
numeraire normalization. It does not duplicate the generic additive
log-sum projective residual in MEL #2050 or import that unmerged module.
No new posterior residual is stated here; #2050 already provides that
mechanism in its own scope.

Exact rational controls: A has diagonal 1/2 and off-diagonal 1/4, q=2,
reference (1,1), initial (1,3), second commodity numeraire. The first
normalized price is (5/7,1), the second (17/19,1), κ=1/3.
The identity preserves all normalized ratios; zero technology yields zero
under Lean's totalized division, not a positive normalized price.
An independent exact integer test ran 160,000 pair contractions for
symmetric matrices whose diagonal and off-diagonal weights lie in {1,2,3,4}
and positive price coordinates in {1,...,10}, with 43,336 equalities and no
violations; 6,400 actual recursive step checks also passed.
These are supplemental checks, not Lean verification.

Verification requested only after authorized focused gate: direct source and client,
warning-fatal, named standard axiom audits and independent kernel replay.
No external PR, legacy branch edits, or native broad CI requested.
