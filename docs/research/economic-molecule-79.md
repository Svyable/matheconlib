# Molecule 79 — Merton × Bellman (held, unverified)

Original target: finite investment/consumption paths with bounded action menus,
optimal continuation and error certificate for prices or state transitions.
Native merged MEL base `9c7e56b7468dcde6736b49f83b382cf6d8b6bf5e`,
StochasticBellman source blob `fc8b0f2bc82bb44a90ca52d788db2d4ae963a62b`.
Uses the existing native finite Model, score, bellman, attained and policyStep;
no duplicate distribution or dynamic optimization carrier. Classical
discrete portfolio optimization, not continuous-time Merton.

The physical model has given finite wealth states, finite base action menus,
nonnegative purchase quantities, zero-purchase fallback and monotone current
consumption utility u(w−px). Conditional next state depends on purchased
quantity/action but not purchase quote. For l≤p≤h the high-price model's menu
is contained in the actual model's, itself contained in the low-price model's.
The exact finite-horizon extrema over quote tables are the two endpoint
models, including changing feasibility. The high-price optimal sequence of
native decision rules is feasible at lower prices and achieves at least its
high-price value. A date can be encoded as a state coordinate; this does not
prove arbitrary price-dependent transition or partial-observation models.

If the endpoint menus agree, equivalently no action obeys lx≤w<hx, and utility
has Lipschitz constant L, quantities≤Q and quote width≤ε, the finite horizon
error is bounded by LQε Σ_{k<n} β^k. No discount less than one is required
for finite horizon, only nonnegativity. The stable-menu requirement is not
part of the exact endpoint theorem, only the continuous tariff.

Concrete three-state example: wealth 0,1,4, buy zero or one investment unit,
consume leftover cash, linear current utility, next wealth four if invested
and zero otherwise, terminal wealth utility, discount one half. At wealth one
the value is 3−p for p≤1 and one for p>1. Thus any positive quote increment
above one causes an exact unit value jump despite unchanged rows and
Lipschitz reward. Under the stable interval [1/2,3/4] the value gap is 1/4,
attaining the one-step smooth bound with L=Q=1 and ε=1/4.

Independent exact arithmetic corroboration (not Lean proof): 91 price
intervals on quarter-unit grid from 0 to 3, with a five-state integer-wealth
variant and quantities 0,1,2; 23 stable and 68 changing menus; 13,650 state/
horizon/quote comparisons through five periods. Both endpoint and stable-menu
error inequalities passed exact integer-scaled arithmetic.

Distinct from #2045 (transition/reward perturbation with matched menus),
#985 (two-period annuity choice), #29 (Ramsey) and #2050 (projective log-sum
eigenvector residual). No pending dependencies imported.

Status: proposed held source; no proof compilation, CI or independent replay
has yet been claimed. Await approved selective verification, not upstream PR.
