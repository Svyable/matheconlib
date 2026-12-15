# Identifying a Roll spread from low-order moments

Research and self-review for [MathEconLib's financial-economics roadmap](https://github.com/matheconlib/matheconlib/issues/273). This note is a written finite-model result with exact computational controls, not a Lean proof or a proposal to merge library code.

## Model

Let B_t be a stationary binary Markov chain with q = E[B_t] in (0,1), and E[B_(t+1) | B_t=b] = q + ρ(b−q). The centered price change is Y_t = s(B_t−B_(t−1)) + ε_t for s > 0 (the full spread). The noise vector is independent of the sign vector. Moment and independence requirements for noise differ between the two results.

## 1. Two lags and a signed third moment

Take centered independent noise at the three relevant dates with finite third moments (not necessarily identically distributed). Write γ_j = Cov(Y_t,Y_(t+j)), A = −γ_1 > 0, and M = E[Y_t²Y_(t+1)]. Then

    ρ = γ_2 / γ_1
    s² = 4A / (1−ρ)² + (M/A)²
    q = (1 + M/(As))/2.

Proof. Iterated conditional expectation yields Cov(B_t,B_(t+j)) = q(1−q)ρ^j. Differencing twice gives γ_j = −s²q(1−q)(1−ρ)²ρ^(j−1) for j=1,2. Each direction of sign flip has stationary probability c = q(1−q)(1−ρ). Conditioning on B_t after a flip yields E[(ΔB_t)² ΔB_(t+1)] = c(1−ρ)(2q−1). Centering and independence kill the noise terms, so M = As(2q−1); then use 4q(1−q)+(2q−1)²=1.

The balanced s=2 model and the q=4/5, s=5/2 model at ρ=1/2 both give (γ_1,γ_2)=(−1/4,−1/8), but M=0 and M=3/8 respectively. This is identification from population moments, not a claim that the two full data laws coincide.

If the noise has pairwise zero covariance at lags one and two and exchangeable adjacent pairs, replace M by (E[Y_t²Y_(t+1)]−E[Y_tY_(t+1)²])/2. Stationary binary signs are reversible, so reversing the three sign states swaps and negates the increments. Noise contributes no antisymmetric term. Zero autocorrelation alone is insufficient: for iid U_t uniform on {−1,0,1}, the noise ε_t=U_t+U_(t−1)²−2/3 has zero autocorrelations, but forward and reverse mixed third noise moments 2/9 and 0.

## 2. One adjacent pair and two fourth cumulants

Here assume centered independent adjacent noises with finite fourth moments. With X=Y_t and Y=Y_(t+1), use

    K31 = E[X³Y] − 3 E[X²] E[XY]
    K22 = E[X²Y²] − E[X²] E[Y²] − 2 E[XY]².

Mixed cumulants cancel the independent noise. Let V = Var(s ΔB_t). Each bounce is 0 or ±s, and consecutive nonzero bounces have opposite signs. Therefore K31=−s²A+3VA and K22=s²A−V²−2A². Set λ=V/A=2/(1−ρ). The candidate λ values solve

    λ² − 3λ + 2 + (K31+K22)/A² = 0.

For each real root λ, compute V=Aλ, W=3V−K31/A, and μ²=1−V²/(AW). Keep only λ>0, W≥V²/A and λ≥1+sqrt(μ²). Each kept root gives s=sqrt(W), ρ=1−2/λ and |2q−1|=sqrt(μ²). The last inequality is exactly the constraint that both transition flip probabilities (1±μ)/λ are at most one. Conversely these tests construct a valid stationary sign chain reproducing the summaries. If also matching the two observed variances, require each to be at least V and assign the excess to independent noise. The sign of μ is not identified by these statistics.

**Sharp uniform restriction.** The three summaries identify s and ρ throughout the class ρ≥−1/3, not merely for ρ≥0. Indeed λ≥3/2 and 3λ−λ² is strictly decreasing there. For any weaker lower cutoff choose balanced chains with λ=3/2±e, 0<e<1/2 sufficiently small, A=1 and s=λ. These genuinely admissible chains have distinct spreads but agree on A=1, K31=3λ−λ² and K22=−2. Their observed variances can also be made equal by adding independent noise to the lower-variance model. Thus the boundary concerns these specific summaries; it is not a nonidentification result for the full adjacent-pair law.

## Self-review and provenance

- No division by a vanishing signal: A>0 and ρ<1 are required. Perfect persistence, a constant sign, or zero spread is not identified by these formulas.
- The two-lag result retains the sign of imbalance. The adjacent-pair result instead trades fourth moments and independent adjacent noise for a shorter observation window. Neither is a finite-sample estimator guarantee or permits adverse selection as stated.
- [Chen, Linton and Yi (2017), §4](https://doi.org/10.1016/j.jeconom.2017.06.013) already give broader characteristic-function identification for Markov order flow under different conditions. [MathFin](https://formal-applied-math.github.io/formal-mathfin/m/MathFin.Markets.Microstructure.RollSpread.html) formalizes classical Roll. No priority claim. The potential contribution is the explicit low-moment inverse, its feasible-summary check, and the sharp boundary.
- For a first Lean contribution, prove the signed third-moment formula via a finite expectation over three signs (four for lag two). Leave the adjacent-pair result as a separate extension; no general cumulant API is needed.

## Exact replay

Copy the following into Node.js. Explicit errors, no floating point. Expected: 2,250 sign-path controls and 870 sharpness controls. The replay checks the noiseless moment algebra; noise cancellation is proved above.

```javascript
let count = 0;
for (let q = 1n; q < 10n; q++) for (let r = 0n; r < 10n; r++)
for (let s = 1n; s <= 25n; s++) {
  const D = 10000000n;
  let A = 0n, B = 0n, M = 0n, reverse = 0n, V = 0n, P = 0n, Q = 0n;
  for (let i = 0n; i < 16n; i++) {
    const [a,b,c,d] = [0n,1n,2n,3n].map(j => (i >> j) & 1n);
    const m = x => x ? q : 10n-q;
    const T = (x,y) => (x === y ? 10n*r : 0n) + (10n-r)*m(y);
    const w = m(a)*T(a,b)*T(b,c)*T(c,d);
    const [x,y,z] = [s*(b-a),s*(c-b),s*(d-c)];
    A -= w*x*y; B -= w*x*z; M += w*x*x*y;
    reverse += w*x*y*y; V += w*x*x; P += w*x*x*x*y; Q += w*x*x*y*y;
  }
  const k = D*(A-B)**2n, K31 = P*D+3n*V*A, K22 = Q*D-V*V-2n*A*A;
  if (!(10n*B === r*A && M === -reverse &&
      s*s*k*A*A === 4n*A**5n+k*M*M &&
      K31 === -s*s*A*D+3n*V*A &&
      K22 === s*s*A*D-V*V-2n*A*A)) throw Error('identity failed');
  count++;
}
let controls = 0;
for (let d=3n; d<=60n; d++) for (let i=1n; 2n*i<d; i++) {
  const D=2n*d, L=3n*d-2n*i, H=3n*d+2n*i;
  if (!(L>D && L<H && H<2n*D && 3n*L*D-L*L === 3n*H*D-H*H))
    throw Error('sharpness failed');
  controls++;
}
console.log({count, controls});
```
