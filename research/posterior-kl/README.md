# Posterior KL robustness: sharp finite likelihood-perturbation consumer

**Research handoff, 23 Dec 2026.** Written proof; separate scalar Lean candidate is uncompiled. No upstream action, no library import changes, no certification or novelty claim. This file complements (does not implement or replace) [#1032](https://github.com/matheconlib/matheconlib/issues/1032)'s canonical KL/support/Gibbs and entropic CE work. It supplies a downstream consumer for [#550](https://github.com/matheconlib/matheconlib/issues/550). The sharp existing TV bound in #550 is not replaced.

## Exact theorem

Let `d : FinDist Θ` be a prior, `L,Q : Θ → ℝ` nonnegative likelihoods with evidence `E_d L > 0`. Suppose `D ≥ 0` and

```
exp(-D) L(θ) ≤ Q(θ) ≤ exp(D) L(θ)
```

for every θ. The normalized exact posterior p and perturbed posterior q have the same support and positive evidence. For D>0 set

```
t = exp(2D),  b = log(t)/(t-1),  Ψ(D) = b - 1 - log(b).
```

Set Ψ(0)=0 separately. Prove both

```
KL(p || q) ≤ Ψ(D)
KL(q || p) ≤ Ψ(D).
```

Each bound is attained by a two-state example, separately for each orientation of KL. The two maxima need NOT be attained by the same unordered pair in both directions. Do not replace the stated bounds with a symmetric KL sum claim.

### One proof spine for both directions

For positive posterior atoms p(θ)>0 define R(θ)=exp(D)Q(θ)/L(θ); on zero atoms set R=1, never dividing by zero. Evidence positivity follows from the lower bound. Common support follows from the pointwise inequalities and nonnegative prior. Hence 1≤R≤t, μ=E_p R and q=pR/μ.

The exact finite identity on common support is

```
KL(p || q) = log μ - E_p(log R).
```

Concavity of log gives log R≥b(R−1), so KL(p||q)≤log μ−b(μ−1). For x=bμ>0, log x≤x−1 implies

```
log μ−b(μ−1) ≤ b−1−log b.
```

This is the weighted Specht reverse arithmetic/geometric mean inequality in logarithmic form. No calculus, finite nonzero support lower bound, or new probability type is needed.

The same argument gives the forward orientation without another inequality: use q as the base law and R'=t/R. This is still in [1,t], its q-normalizer is t/μ, and qR'/(t/μ)=p. Thus both KL orientations obey one common budget.

For comparison with an equivalent convex-chord form, A=t log(t)/(t−1)=tb. Since A−b=log t, Ψ=A−1−log A as well. Natural logarithms are required.

### Sharpness and boundary controls

For t>1, strict log inequalities give 1/t<b<1: log t<t−1 and log(1/t)<1/t−1. Consequently μ*=1/b lies strictly between 1 and t.

On two states choose prior p, likelihood L=(1,1), and Q=(exp(-D),exp(D)), with

```
p(high) = λ = (1/b - 1)/(t - 1),
p(low)  = 1-λ,
R       = (1,t).
```

Both probabilities are strictly between zero and one. Then E_p R=1/b, q(high)=p(high)t/μ*, the log-chord equality holds at the two endpoints, and the scalar envelope is attained. This proves the reverse KL bound is sharp. To attain the forward bound swap L,Q in the two-state instance (same prior, same perturbation D, hypotheses symmetric). Extra zero-prior states may be appended.

Concrete D=log 2: t=4, b=log 4/3 and λ=(3/log 4−1)/3. The exact bound is log 4/3−1−log(log 4/3) (approximately 0.2340761491 nats); p(high)≈0.3880141871, q(high)≈0.7172025062. This is a transparent comparison fixture, not a numerical proof.

Falsifier/edge tests:
- D=0 forces L=Q and identical posterior; Ψ(0)=0, so do not evaluate the fraction at t=1.
- A zero prior atom or a common zero likelihood contributes zero to both sums. The guarded R=1 there keeps every identity valid.
- Constant Q/L on prior support gives identical posteriors although the bound can be positive.
- Opposite point masses have extended KL=∞ (not the totalized real log-regret zero).
- Fixed-support strictness cannot be transported to arbitrary extended KL equality: a nontrivial information-losing map can preserve ∞.
- A single reverse bound is enough; the swap must explicitly preserve normalizer, not conflate KL orientations.

Pinsker gives TV≤sqrt(Ψ(D)/2) and the bounded/payoff-span consequence after #804. **Do not market this as an improvement to #550's sharp TV bound**: at D=log 2 it gives about 0.3421 whereas #550's exact tanh(D/2) bound is 1/3. The new useful output is the sharp KL budget, which composes through data processing and information-based certificates. With h ≤ k in span, use existing expectation-TV bound. When evaluating a finite-action decision, taking maxima preserves the uniform per-action bound. No dynamic-recursion issue here.

## Reuse map — avoid duplicate implementations of Grok's active work

#1032 already proposes support-gated KL, extended KL, zero/equality cases, Gibbs optimizer/attainment, CE, then DPI and Pinsker. The latter two have existing fork proofs. All links below are frozen to the current open #62 head, **1bc3393a4b8010c7ea27e28fd28048f7edfce713** (review stack base `review/upstream-base-f3dd0b4`; fork-only, not main).

- [ScoreRegret.lean L317](https://github.com/Svyable/matheconlib/blob/1bc3393a4b8010c7ea27e28fd28048f7edfce713/MathEconLib/Probability/FinDist/ScoreRegret.lean#L317): `logRegret μ ν := ∑ a, μ a * log (μ a / ν a)`. Canonical `klDivReal μ ν hsupp` agrees definitionally after unfolding if it uses the same finite sum, but this legacy totalized sum is not KL off support. L331 has the opposite-Dirac support falsifier. L694 `two_mul_tv_sq_le_logRegret (μ ν : FinDist α) (hsupp : ∀ a, ν a = 0 → μ a = 0)`; L773 sqrt-TV, L781 bounded-payoff corollaries, L792 support-aware nonnegativity. These came through fork [#69](https://github.com/Svyable/matheconlib/pull/69), head 42840378c504f354a18d2f21cde75cbc01a27d08, merge c694ebf18eb7b5a865206aff9fde14f01464560f. Earlier #61 had a different score-regret API merged on fork main.
- [GarblingKernel.lean L490](https://github.com/Svyable/matheconlib/blob/1bc3393a4b8010c7ea27e28fd28048f7edfce713/MathEconLib/Probability/FinDist/GarblingKernel.lean#L490): `logSum_le` with support; L551 `garble_support K μ ν hsupp`; L573 `logRegret_garble_le K μ ν (hsupp : ∀ y, ν y = 0 → μ y = 0)`; L625 coarse TV from log regret. Fork [#73](https://github.com/Svyable/matheconlib/pull/73), head fcd40a1cf1e50d57ca8d4a718b11c8fbee1eb409, merge 2eda92ca2e59101b11b7569d59096046a3620dd6. ENNReal DPI proof split on support: on-support by finite DPI and ofReal monotonic, off-support RHS=⊤ trivial.
- [LogRegretEquality.lean L100](https://github.com/Svyable/matheconlib/blob/1bc3393a4b8010c7ea27e28fd28048f7edfce713/MathEconLib/Probability/FinDist/LogRegretEquality.lean#L100): `logSum_eq_iff`; L259 `RatioPreserved K μ ν := ∀ y z, K y z ≠ 0 → μ y * garble K ν z = garble K μ z * ν y`, L314 equality iff under support, L349 strict iff, L400 support falsifier. Fork [#83](https://github.com/Svyable/matheconlib/pull/83), head 1c11a4d82a1a11ca896cb7addfbb365bba966741, merge 73356460f3a17445c77595f072de001eaeb00106. The backward equality of totalized real log-regret is unconditional, **not** a reason to drop support from the forward iff or to assert a canonical extended equality iff.
- Shared half-L1 API [upstream #804](https://github.com/matheconlib/matheconlib/pull/804) is still an open draft at b401c890031779f5d8161fc07f2c2faa62c1c1c9, not merged. [TotalVariation.lean](https://github.com/matheconlib/matheconlib/blob/b401c890031779f5d8161fc07f2c2faa62c1c1c9/MathEconLib/Probability/FinDist/TotalVariation.lean) defines FinDist.tv with the same half-L1 convention and `expect_sub_le_tv_mul_of_span_le` plus `abs_expect_sub_le_tv`. Port old TV references to that shared definition rather than introducing another one.
- [Live FinDist Basic.lean](https://github.com/matheconlib/matheconlib/blob/main/MathEconLib/Probability/FinDist/Basic.lean) L75: support filters positive pmf; with nonneg, subset iff ∀a,d.pmf a=0→q.pmf a=0. Bridge this once.

## Important qualification to the #1032 measure bridge

**The bridge needs measurability of singleton atoms.** `FinDist.toMeasure` in [Measure.lean](https://github.com/matheconlib/matheconlib/blob/main/MathEconLib/Probability/FinDist/Measure.lean#L146) takes arbitrary `[MeasurableSpace α]`; on the indiscrete measurable Bool space distinct point masses induce identical measures. Measure KL then equals zero and finite KL equals ∞. Therefore require `[MeasurableSingletonClass α]` (or `[DiscreteMeasurableSpace α]`) for both `toMeasure_absolutelyContinuous_iff` and `klDiv_toMeasure`. "Unconditional" means no additional support hypothesis on the extended bridge, not arbitrary measurable structure. Existing `expect_eq_integral` requires the same singleton typeclass.

Pinned Mathlib 4.36 source [KullbackLeibler/Basic](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/InformationTheory/KullbackLeibler/Basic.lean) gives `klDiv_of_ac_of_integrable`, `klDiv_of_not_ac`, `integral_llr_add_sub_measure_univ_nonneg` and `klDiv_eq_zero_iff`. On support use `Measure.setIntegral_toReal_rnDeriv'` on singletons (RadonNikodym source), solve d({a})*RN(a)=q({a}) for q-positive atoms, and use `expect_eq_integral` + sum congruence with zero branch. Both finite laws are probability measures, so the correction ν.real univ−μ.real univ cancels. The off-support branch is immediate from measure absolute continuity failure. Do not use ENNReal.toReal to define extended KL: toReal(∞)=0.

## Proposed implementation boundary and provenance

Once #1032 exact-head contracts are stable, the smallest independent library endpoint is the finite reverse-Jensen scalar lemma in this directory, then `posterior_klDivReal_le` for the existing posterior normalization. The scalar candidate imports Mathlib only; it is not in any umbrella import, no compiler was available for this research handoff. Compile warning-fatal on the pinned toolchain, independent proof audit and standard axioms before any claim of verified Lean. The exact binary attainment proof is written above, not formalized here. Use a discrete measurable Bool/Fin 2 fixture and zero-prior third atom when promoting. No code copied from donor.

Classical source: W. Specht, reverse arithmetic-geometric mean inequality (1960); see the weighted formulation in Y. Seo, [Arithmetic-geometric mean inequality discussion](https://www.osaka-kyoiku.ac.jp/~yukis/study/mathPDF/S-2012-TheAri.pdf). The scalar proof here is the elementary chord proof, no novelty asserted. #550 credits Robert Kirkby's Apache-2.0 posterior-stability source; preserve that attribution. #1032 already credits Anthropic's [finite-probability donor note 000017](https://github.com/anthropics/crypto-notes/tree/main/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Divergence) as statement inspiration; reuse the existing fork-authored finite proofs above, not duplicate them. No external PR requested or opened.
