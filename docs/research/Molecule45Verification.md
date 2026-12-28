# Molecule 45: Samuelson × Farkas public-good provision

Native parent [MEL #1656](https://github.com/matheconlib/matheconlib/pull/1656), exact `e922e9f3939acf719deb636a54fc101f96268541`, uses inequality-only complementary slackness from [#1361](https://github.com/matheconlib/matheconlib/pull/1361) and Alexis Akira Toda's algebraic Farkas foundation [#881](https://github.com/matheconlib/matheconlib/pull/881). FiniteLP blob `06b13e15616059132bb1f5c5044aa74c2e6ec6ef`; Farkas blob `973560bb6f1bbc63886c7376d244f4af2b13a517`, byte-identical to Toda's exact branch `5a407d4134d427ce03d2492c8c99fbdea9b806c1`. No generic solver or core API change.

Scope search: #1673 studies indivisible coalition-stable project finance, #1821 rival public budget allocation, #1433 spare-capacity transfer, #1436 facility cover. This example is nonrival common provision with individual benefit saturation, not those models or a generic LP.

## Mathematical result

One common divisible quantity g is bought once for cost c per unit. Every beneficiary i may receive y_i between zero and min(g,u_i), earning v_i y_i. Capacity B bounds g. With nonnegative B,c,u,v, native finite LP strong duality attains both primal welfare and a supporting dual bill.

The explicit dual variables are p ≥ 0 (provision scarcity), l_i ≥ 0 (access prices), m_i ≥ 0 (individual saturation prices). They satisfy sum_i l_i ≤ c+p and v_i ≤ l_i+m_i. The bill Bp+sum_i u_i m_i is a global welfare upper bound; equality is equivalent to native complementary slackness. Primal saturation y_i=min(g,u_i) can be attained simultaneously. The exact welfare gap separates unused shared capacity, reduced provision return, unused beneficiary access and caps, and reduced benefit returns.

When g>0, sum_i l_i=c+p. For canonical saturation, sum_{g<u_i} v_i ≤ c+p ≤ sum_{g≤u_i} v_i, with ties handled by the two one-sided marginal sums. If g<B, p=0. If additionally every beneficiary is strictly unsaturated, sum_i v_i=c, the ordinary Samuelson interior sum. These are supporting planner certificates, not a strategic financing rule, Lindahl market existence, or a general differentiable equilibrium theorem.

Exact example: two beneficiaries each value one useful unit at 3/4, cap one, unit provision cost one. Each alone loses if paying the full cost of any positive level, yet together attain net welfare 1/2 at unique provision level one. Capacity B=1 supports p=1/2, l_i=3/4, m_i=0. Capacity B=2 supports p=0, l_i=1/2 and m_i=1/4, the interior saturation case. At zero provision the whole gap is idle shared capacity in the first certificate. This proves aggregate economic benefit, not whether individual users would voluntarily contribute or how a government should tax them.

## Local verification

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake build MathEconLibTest.Optimization.SharedPublicGood
lake env lean -DwarningAsError=true MathEconLibExamples/Choice/SharedPublicGood.lean
lake env lean -DwarningAsError=true MathEconLibTest/Optimization/SharedPublicGood.lean
lake env lean -DwarningAsError=true docs/research/Molecule45Audit.lean
for m in MathEconLibExamples.Choice.SharedPublicGood MathEconLibTest.Optimization.SharedPublicGood MathEconLib.Optimization.FiniteLP MathEconLib.ForMathlib.LinearAlgebra.Farkas; do
  lake env leanchecker --verbose "$m" || exit $?
done
```

- Focused native build 2,373 jobs, exit 0, no warnings in the two new modules.
- Both direct warning-fatal source checks: exit 0.
- 37 new audited named declarations (10 production theorems, 13 regression theorems, 14 definitions/abbreviations), plus three native donor endpoints. All 40 audits standard-only (two axiom-free type abbreviations, remaining 38 use only propext, Classical.choice and Quot.sound).
- Separate sequential independent target-module kernel replays of both new modules, FiniteLP and Farkas: exit 0.
- No sorry, admit or custom axioms in new source.
- Independent exact-integer finite corroboration: u_i,v_i∈{0,1,2,3} for two beneficiaries, c∈{0,…,6}, B∈{0,1,2,3}; 7,168 systems, 14,896 distinct breakpoint candidates, 8,272 attaining breakpoints (2,832 positive, 912 positive interior, 5,440 zero; 1,029 systems with tied breakpoint optima). Constructed explicit matching nonnegative prices and checked all complementarity identities at every optimum; zero discrepancies. This is an independent test, not proof or an empirical frequency.
- No hosted CI run, external PR or main merge.

Source SHA256 `2313ca12259f9303bf074ca1ebcfc6b3ff6c75804f3b457ad24c7bb248db7239`.
Regression SHA256 `23197497bb3e5c6699aa45c7839c5ac0a37637a2fe239cf818380eb63a11d2d6`.
Audit SHA256 `fde0788e0a52d90d0478fc184602a00ab4e4e8d6f9b1148bfcef43c64e22591a`.

AI-assisted development; no mathematical-priority claim. Proof scope is exactly the kernel-checked declarations.
