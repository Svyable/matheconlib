# MathEconLib — contributor research portfolio

Last updated: 2026-12-03

This is our prospective research agenda, not an upstream roadmap, maintainer commitment, or claim of machine verification. Read [CLAUDE.md](CLAUDE.md) for the contribution and review contract. Upstream [DESIGN.md](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md), [CONTRIBUTING.md](https://github.com/matheconlib/matheconlib/blob/main/CONTRIBUTING.md), [REVIEWING.md](https://github.com/matheconlib/matheconlib/blob/main/docs/REVIEWING.md), and [TOOLING.md](https://github.com/matheconlib/matheconlib/blob/main/docs/TOOLING.md) take precedence. Check actual issue, branch, review, and CI status before working; this document is not a live status tracker.

## Research strategy

Think broadly, formalize precisely, submit narrowly, and accumulate what we learn. Build classical foundations with identifiable modern clients, then advance toward contemporary published research and frontier work. A flexible portfolio heuristic is 50% foundations, 35% modern published research, and 15% frontier research; this is neither a quota nor a reason to open speculative issues.

- Prefer results with mathematical reach and real downstream economic use over complexity for prestige.
- Start from the actual economic model and the paper's statements, not the desired conclusion. Record scope, adapted assumptions, and omitted results.
- Reuse existing MathEconLib and Mathlib primitives. Keep one integrated library; new economic fields do not need parallel foundations.
- Each research step should be independently reviewable. Require an actual client for additional shared abstractions and coordinate design before implementation where required.
- Keep proposals, committed prototypes, compiled proofs, CI results, and merged contributions distinct. Do not flood upstream with issues or PRs.
- Treat the reading list as leads to investigate, not a claim that any entire paper is or will be formalized. Verify citation details and exact theorem contracts against the source before submitting.

## Milestone: a substantive econometrics collection

Snapshot verified against upstream GitHub on 2026-12-03. Live PRs and their exact-head checks remain authoritative; do not infer maintainer acceptance or merge readiness from a green build alone.

| Contribution | State at snapshot | Verification evidence |
|---|---|---|
| [#380 — Bounded exclusion](https://github.com/matheconlib/matheconlib/pull/380) | Merged | Reviewed foundation; reusable finite conditional-expectation lemmas and worked IV application |
| [#418 — Local average treatment effects](https://github.com/matheconlib/matheconlib/pull/418) | Draft, open; CI passed | Head `c1f751e`; [CI #47114037821](https://github.com/matheconlib/matheconlib/actions/runs/47114037821) completed successfully, including all-project build, import/header checks and proof-integrity step |
| [#419 — Arbitrary exclusion sets](https://github.com/matheconlib/matheconlib/pull/419) | Draft, open; CI in progress | Head `8e87a68`; [CI #47118181508](https://github.com/matheconlib/matheconlib/actions/runs/47118181508); no passing result asserted |
| [#420 — Frisch–Waugh–Lovell without rank assumptions](https://github.com/matheconlib/matheconlib/pull/420) | Draft, open; CI in progress | Head `2661d57`; [CI #47118920163](https://github.com/matheconlib/matheconlib/actions/runs/47118920163); no passing result asserted |

The three independent follow-ups were refreshed onto upstream main `d1703fbf7eac2995057e2b3a6f5de156849e5376`, after #380 merged. Each targets main and does not depend on either sibling PR. Keep them separate; refresh and revalidate affected imports after upstream changes, including sibling merges. #420 contains 371 additions across five files, with the mathematical implementation preserved from the earlier FWL branch. Consecutive PR numbers are a milestone, not a success metric: correctness, scope, reuse, review and integration matter.

Immediate priority: verify the exact latest heads of #419 and #420, review #418's successful checks and remaining reviewer requirements, and respond to actual maintainer feedback. Draft status is not approval to merge. Avoid further speculative PRs until the current queue is under control.

### Coordination update — December 4, 2026 (Chicago time)

**Pause new econometrics PRs and implementation initiatives** until the incoming econometrics lead establishes priorities, per [Bo's public request](https://github.com/matheconlib/matheconlib/pull/419#issuecomment-7393910486). Continue responding to existing review requests and maintaining existing PRs. This supersedes earlier prospective sequencing; it is not a ban on mathematical reading or internal planning.

[#419's latest head b999918](https://github.com/matheconlib/matheconlib/pull/419) is open, not draft; [CI #47147575946](https://github.com/matheconlib/matheconlib/actions/runs/47147575946) passed all-project build, proof integrity, headers and imports; warnings unchanged (81 to 81). Approval and integration queue remain pending. This dated evidence does not replace checking live PR status.

### Population identification — deferred research candidate

[Bo's non-blocking observation on #419](https://github.com/matheconlib/matheconlib/pull/419#pullrequestreview-6199621509) identifies a measure-level generalization. Credit the observation to Bo Cowgill; the mathematical sketch below is prospective, not a compiled proof or accepted API. Do not open a new issue or PR or implement until coordinated with the incoming lead.

- Arbitrary measurable state space with probability measure μ, measurable binary instrument Z, strictly positive probability of both events A_z = {Z = z}, integrable real P and Q, and arbitrary S : Set ℝ. The instrument remains binary; no topology or convexity of S is needed.
- Define group means through normalized restricted integrals, or existing conditional-on-event APIs if appropriate. For integrable X, m_z(X) = (∫_{A_z} X dμ) / μ(A_z) in real-valued notation; ΔX = m_1(X) − m_0(X). Positive group probabilities justify normalization, and integrability passes to restricted measures.
- A slope is structurally compatible if there exist a real intercept a and integrable U with Q = a + βP + U (state explicitly whether pointwise or μ-almost everywhere; prefer a.e. for measure-theoretic equivalence classes, subject to design agreement) and ΔU ∈ S. Linearity gives necessity, and a = 0, U = Q − βP gives sufficiency and integrability. Thus the sharp set is the same affine preimage, including the zero-stage universal/empty cases. No regression-rank, nonzero first-stage, or density assumption is necessary.
- For an approved implementation, inspect current Mathlib and MathEconLib measure APIs first, then prove finite specialization via FinDist.toMeasure, expect_eq_integral, and the event-mass bridges to avoid parallel APIs. Check normalized conditional means agree on finite discrete spaces; exact sample arithmetic remains finite. The recent #423 changes include FinDist.toMeasure_apply and FinDist.toMeasure_real_apply; inspect exact upstream declarations and hypotheses before reuse.
- Keep identification separate from inference and empirical validity; pointwise versus a.e. equality, nonintegrable variables, null groups, and zero first stage must be explicit. Placement, ownership, and whether to pursue this at all remain with the incoming lead.

## Track 1 — Econometrics: identification and regression geometry

### 1A. Robust identification

| Stage | Candidate scope | Coordination |
|---|---|---|
| Bounded exclusion | Sharp slope set under symmetric mean-exclusion violations; exact exclusion with nonzero first stage | [PR #380](https://github.com/matheconlib/matheconlib/pull/380), [#311](https://github.com/matheconlib/matheconlib/issues/311) |
| Arbitrary exclusion sets | Affine preimage, one-sided/disconnected restrictions and zero first stage | [#400](https://github.com/matheconlib/matheconlib/issues/400); [PR #419](https://github.com/matheconlib/matheconlib/pull/419) |
| Local average treatment effects | Finite potential outcomes, full-profile independence, support-wise monotonicity and positive complier mass; observed-data bridge to the same Wald estimand | [PR #418](https://github.com/matheconlib/matheconlib/pull/418); independent of #419 |
| Falsification-adaptive identification | Start with a precisely scoped binary/finite-IV specialization; characterize minimum relaxations that admit a structural model | Future design candidate; distinguish scalar breakdown from multidimensional falsification frontiers |
| Multiple instruments | Vector moment restrictions and joint admissibility sets; derive intersections only under a justified common structural model | Future design candidate |

Reading sequence: Wald (1940), *The Fitting of Straight Lines if Both Variables Are Subject to Error*; Imbens & Angrist (1994), *Identification and Estimation of Local Average Treatment Effects* ([DOI](https://doi.org/10.2307/2951620)); Conley, Hansen & Rossi (2012), *Plausibly Exogenous* ([DOI](https://doi.org/10.1162/REST_a_00139)); Masten & Poirier (2021), *Salvaging Falsified Instrumental Variable Models* ([DOI](https://doi.org/10.3982/ECTA17969)). For terminology, Tamer (2010), *Partial Identification in Econometrics*, and Lewbel (2019), *The Identification Zoo* ([DOI](https://doi.org/10.1257/jel.20181361)). Keep population identification, estimation, causal interpretation, and statistical inference separate.

Architecture: reuse FinDist and BinaryInstrumentData where relevant, with potential-outcomes models connected through explicit observed-data maps. Audit existing probability API before extracting total expectation or support-congruence helpers. Do not presume a shared IV layer is approved.

### 1B. Regression geometry and partialling out

[PR #420](https://github.com/matheconlib/matheconlib/pull/420) adds a second mathematical foundation alongside IV: finite-family least squares in real inner product spaces. The development uses Mathlib's spans and orthogonal projections, with no full-rank hypothesis and no new core layer. Its proposed contracts are:

- `IsLeastSquaresCoeff` and `isLeastSquaresCoeff_iff_norm_le`: normal equations characterize global residual-norm minimization.
- `residualMaker`: projection onto the orthogonal complement of the first regressor block's span.
- `frisch_waugh_lovell`: the set of admissible second-block coefficients in long-regression minimizers equals the set of coefficients minimizing the residualized regression. Do not claim unique coefficients under rank deficiency.
- `residual_eq_of_isLeastSquaresCoeff`: equality of long and residualized regression residuals.
- `isLeastSquaresCoeff_residualized_iff`: residualizing the outcome is unnecessary for the coefficient solution set when the regressors have been residualized.
- Single-regressor and intercept corollaries, including demeaning; the supplied three-observation witness gives slope 7/2 and intercept 1/2.

Source sequence: Frisch & Waugh (1933), *Partial Time Regressions as Compared with Individual Trends* ([DOI](https://doi.org/10.2307/1907330)); Lovell (1963), *Seasonal Adjustment of Economic Time Series and Multiple Regression Analysis*, Section 4 ([DOI](https://doi.org/10.1080/01621459.1963.10480682)). These citations and theorem descriptions are taken from the draft module; audit the actual papers and all formal contracts before submission as verified research.

Potential downstream research, in order of dependencies rather than promised delivery:

| Candidate | Scope and guardrails |
|---|---|
| Rank-deficient and redundant controls | Add a concrete collinear-design witness if needed in review: nonunique coefficients with the same fitted values/residual, and equality of coefficient solution sets. Do not infer existence or uniqueness from an iff alone. |
| Omitted-variable comparisons | Derive exact finite-sample coefficient identities with appropriate estimability/denominator conditions. Separate algebra from causal omitted-variable bias. |
| Fixed effects and within transformations | Identify the subspace generated by group indicators, prove the projection equals within-group demeaning for the chosen model, and handle empty groups/redundant indicators explicitly. |
| Partialling out in IV | Explore residualized instrument/regressor/outcome identities with controls as a bridge to #380/#418/#419. FWL for OLS does not itself prove an IV result or conditional identification; specify moment conditions and relevance separately. |
| Modern orthogonal-score methods | Investigate double/debiased machine learning (Chernozhukov et al., 2018, *Double/debiased machine learning for treatment and structural parameters*) as a longer-term client. Start with a narrowly stated population orthogonality identity; cross-fitting, nuisance estimation, rates and asymptotic inference require separate probability/statistics developments. |

These are research leads, not approved designs or implemented results. Keep regression geometry, causal identification, and sampling inference distinct. Audit the existing Mathlib projection and linear-algebra APIs before extracting shared regression abstractions.

## Track 2 — Macroeconomics and growth

| Stage | Candidate scope |
|---|---|
| Solow and Golden Rule | [#416](https://github.com/matheconlib/matheconlib/issues/416): discrete-time square-root production, all nonnegative fixed points, selected steady-state branch, saving and consumption comparison |
| Productivity comparative statics | Introduce a technology parameter only with a concrete application; distinguish capital and consumption effects |
| Endogenous technological progress | A narrowly specified knowledge-production model with explicit assumptions, separate from Solow |
| Research productivity | Growth-accounting identities and a scoped specialization motivated by declining research productivity |
| AI and growth | Task-level productivity aggregation, substitution, bottlenecks and automation; do not equate task savings with aggregate growth without the necessary weights and assumptions |

Reading sequence: Solow (1956), *A Contribution to the Theory of Economic Growth* ([DOI](https://doi.org/10.2307/1884513)); Phelps (1961), *The Golden Rule of Accumulation* ([source](https://www.jstor.org/stable/1812790)); Bloom et al. (2020), *Are Ideas Getting Harder to Find?* ([DOI](https://doi.org/10.1257/aer.20180338)); Acemoglu (2025), *The Simple Macroeconomics of AI* ([DOI](https://doi.org/10.1093/epolic/eiae042)). Review current AI-growth research separately, distinguishing working papers from established published results.

Keep zero capital, positive steady-state existence, branch selection, global convergence, transition dynamics and lifetime welfare logically distinct. Do not infer convergence or general optimal saving from a fixed-point example.

## Track 3 — Labor economics and the value of time

The independent playful Time = Money project motivates a serious economic question, not a literal equivalence of physical time and money. Do not port the joke paper wholesale.

First candidate: Becker-inspired time allocation and the opportunity cost of leisure. For total time T, nonnegative work h and leisure l, consumption c, wage w >= 0, and nonlabor income m, specify h + l = T and c <= w*h + m, with nonnegative consumption. Eliminate work using h = T - l to obtain c + w*l <= w*T + m while retaining 0 <= l <= T and c >= 0. Prove both directions and transfer utility maximizers under the explicit representation map. The wage is the budget trade-off in this model, not a universal value of time.

Reuse the existing [budget project example](https://github.com/matheconlib/matheconlib/blob/main/MathEconLibExamples/Choice/BudgetProject.lean), Choice.maximizers and Preference.ofUtility where appropriate; inspect Choice.Map and related lemmas for transport before adding API. Keep the first example focused. A prior targeted search found no direct open time-allocation issue, but recheck current upstream and coordinate via [#234](https://github.com/matheconlib/matheconlib/issues/234) before opening a new design issue. [#201](https://github.com/matheconlib/matheconlib/issues/201) is related consumer-choice work, not a dependency by default.

Candidate sequence:

1. Feasible time/money budget equivalence and maximizer transport, including zero wage and corner solutions.
2. Labor–leisure optimization with explicit preferences and existence assumptions.
3. Reservation wages and wage-hour choices; distinguish income and substitution effects.
4. Value of non-work time and workplace flexibility.
5. Household production, automation and task displacement; distinguish leisure, household work and market work rather than treating all non-market time as leisure.

Reading sequence: Becker (1965), *A Theory of the Allocation of Time* ([DOI](https://doi.org/10.2307/2228949)); Aguiar & Hurst (2007), *Measuring Trends in Leisure: The Allocation of Time over Five Decades*; Mas & Pallais (2017), *Valuing Alternative Work Arrangements*; Mas & Pallais (2019), *Labor Supply and the Value of Non-Work Time*. Verify bibliographic details and the exact formal target before publication. A simple market-work/leisure model is not the full Becker household-production framework.

## Track 4 — Resource allocation and productivity

| Stage | Candidate scope |
|---|---|
| Efficient allocation | Two producers with a fixed capital resource and concave production; explicit feasibility |
| Marginal product equalization | Interior optimum characterization with the required differentiability/concavity hypotheses; corner cases separate |
| Allocation wedges | Compare an efficient allocation to a precisely defined distorted allocation, without asserting a universal causal mechanism |
| Misallocation | Narrow specialization motivated by productivity-dispersion research |
| Aggregate output losses | Quantified difference or bound for the specified allocation model, not an empirical estimate for real economies |

Anchor: Hsieh & Klenow (2009), *Misallocation and Manufacturing TFP in China and India* ([DOI](https://doi.org/10.1162/qjec.2009.124.4.1403)). Audit existing competition, supporting-price and welfare developments before scoping a first example; avoid duplicating the shared efficiency work in [#322](https://github.com/matheconlib/matheconlib/issues/322).

## Cross-cutting foundations

| Existing or candidate mathematical tool | Research clients |
|---|---|
| Constrained optimization and choice correspondences | Labor supply, growth, producer allocation |
| Comparative statics and order | Wages, saving, technology, efficiency |
| Finite expectation and conditioning | Identification, treatment effects, uncertainty |
| Fixed points | Growth, equilibrium |
| Inner-product projections and orthogonal decompositions | Rank-free least squares, partial regression, fixed effects, possible future IV bridges |
| Set-valued restrictions | Partial identification, revealed preference |
| Explicit maps and preservation/reflection | Time budgets, observable-data maps, economic accounting |

Inventory actual existing definitions, prove representative caller statements, and only propose additional public API when it provides substantive reuse. Do not create a new module for every row.

## Formalized economic counterexamples

A small, checked countermodel is often the best way to demonstrate the economic importance of a hypothesis (DESIGN P8). Include a positive control and use exact arithmetic or a checked model where possible. These are candidate witnesses, not new verified results.

| Intuitive but false general claim | Candidate counterexample |
|---|---|
| Higher saving always increases steady-state consumption | In the square-root Solow model at depreciation 1/2, moving from saving 1/2 to 3/4 increases steady-state capital from 1 to 9/4 while consumption falls from 1/2 to 3/8. |
| Positive treatment effects imply a positive Wald ratio | The LATE branch contains a two-complier/one-defier example with effects 1, 1, 3 and Wald ratio -1; mechanically verify and document the violated monotonicity assumption. |
| Higher wages necessarily increase labor supply | Construct an explicit preference/income model with a dominating income effect, solve and verify both optima. |
| More aggregate capital guarantees efficient allocation | Compare feasible allocations with the same total resources and different output; separately construct a larger-resource but inefficient allocation if asserting an output comparison. |
| Relaxed exclusion restrictions always yield intervals | A disconnected violation set can yield a disconnected sharp identified set; use the #419 finite two-point example, not an unsupported claim about arbitrary relaxation. |
| Least squares always determines a unique coefficient vector | Candidate FWL regression with redundant regressors: distinct coefficient vectors produce the same fitted value and residual. Prove the explicit example before calling it checked. |

Do not turn counterexamples into blanket claims in the opposite direction. Name the precise proposition refuted, the assumptions satisfied or violated, and the domain of the conclusion.

## Selection and execution cadence

Before proposing the next contribution: check current upstream policies, open issues/PRs, actual reviewer decisions, dependencies, and available Lean execution. Prioritize completing already coordinated contributions over expanding the backlog. A candidate with an existing author or unresolved design question requires coordination rather than competition.

For each selected task, record: source theorem and stable citation; intended specialization; existing APIs and imports; precise theorem statement and weakest assumptions; one meaningful application and relevant boundary case; placement and migration implications; proof and CI evidence on exact SHA; unresolved review questions. Keep live status in the relevant GitHub issue or PR; date any milestone snapshot here and link exact-head evidence. Recheck before acting.

Update this roadmap when a research direction, useful dependency, or durable insight changes. Keep it separate from code and never merge the context branch into upstream contribution branches.
