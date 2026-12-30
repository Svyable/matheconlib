# Molecule 38 — Leontief × Birkhoff (held source)

Status: **unverified candidate**, static inverse price diagnostic. This addresses
the numeraire-independent relative-price component of the original molecule.
It does not formalize convergence of iterative projective price dynamics,
so the broader original scope must be marked partial even after this leaf checks.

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

Verification requested only after authorized focused gate: direct source and client,
warning-fatal, named standard axiom audits and independent kernel replay.
No external PR, legacy branch edits, or native broad CI requested.
