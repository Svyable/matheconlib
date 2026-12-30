# Molecule 99 — symmetry certificate (held candidate)

**Status: proposed Lean source, not compiled or kernel-replayed.** No hosted run requested.
Base: official MEL `9c7e56b7468dcde6736b49f83b382cf6d8b6bf5e`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Uses Daniel Lyng's native finite independent mixed-strategy API and finite two-action
sum expansion (MatchingPennies.lean). This is ordinary finite symmetry, not a
theorem about field Galois groups. No global symmetric equilibrium existence or
equilibrium averaging assertion.

For a finite homogeneous action game, a permutation p of players and a
family e of action permutations carry a profile x to x' with x'(p i)=e(i)(x i).
Payoff covariance and native mixed weights τ(p i)(e(i)a)=σ(i)(a)
give equal expected payoffs by bijective reindexing of both finite sums and products.
The same relation holds after pure unilateral updates. At an invariant incumbent,
deviation gains are constant on player/action pair orbits, so any covering set
of representatives suffices. Unilateral mixed decisions are convex combinations
of pure deviations.

Control: symmetric anti-coordination payoff table [0,1;2,0] in own-action /
opponent-action orientation. Both opposite pure profiles are Nash; independent
equal marginals with mass 1/3 on zero are Nash; averaging the two pure
equilibria's marginals gives mass 1/2 and regret exactly 1/4 (1−3/4).
The orbit compression requires invariant incumbent, and the independent
marginal average is not a correlated distribution over equilibria.

Independent finite arithmetic reconnaissance (not Lean verification): 81
symmetric 2×2 integer-payoff tables with values 0–2, 49 grid profiles each,
3,969 swap-covariance checks, 567 invariant profiles checked against all
seven denominator-6 mixed deviations; no failures. Twenty-two tables with
opposite pure equilibria had a strictly profitable deviation at the independent
equal-weight marginal average.

Proposed focused gate: native warning-fatal build of the two exact modules,
named standard-only transitive axioms, and independent official target-module
replays, then separate native full PR only if promotion is approved.
