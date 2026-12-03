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

## Track 1 — Robust econometrics

| Stage | Candidate scope | Coordination |
|---|---|---|
| Bounded exclusion | Sharp slope set under symmetric mean-exclusion violations; exact exclusion with nonzero first stage | [PR #380](https://github.com/matheconlib/matheconlib/pull/380), [#311](https://github.com/matheconlib/matheconlib/issues/311) |
| Arbitrary exclusion sets | Affine preimage, one-sided/disconnected restrictions and zero first stage | [#400](https://github.com/matheconlib/matheconlib/issues/400); [fork prototype](https://github.com/Svyable/matheconlib/tree/econometrics/exclusion-sets-400) |
| Local average treatment effects | Finite potential outcomes, independence, monotonicity and positive complier mass; observed-data bridge to the same Wald estimand | [LATE branch](https://github.com/Svyable/matheconlib/tree/econometrics/late); coordinate separately from #400 |
| Falsification-adaptive identification | Start with a precisely scoped binary/finite-IV specialization; characterize minimum relaxations that admit a structural model | Future design candidate; distinguish scalar breakdown from multidimensional falsification frontiers |
| Multiple instruments | Vector moment restrictions and joint admissibility sets; derive intersections only under a justified common structural model | Future design candidate |

Reading sequence: Wald (1940), *The Fitting of Straight Lines if Both Variables Are Subject to Error*; Imbens & Angrist (1994), *Identification and Estimation of Local Average Treatment Effects* ([DOI](https://doi.org/10.2307/2951620)); Conley, Hansen & Rossi (2012), *Plausibly Exogenous* ([DOI](https://doi.org/10.1162/REST_a_00139)); Masten & Poirier (2021), *Salvaging Falsified Instrumental Variable Models* ([DOI](https://doi.org/10.3982/ECTA17969)). For terminology, Tamer (2010), *Partial Identification in Econometrics*, and Lewbel (2019), *The Identification Zoo* ([DOI](https://doi.org/10.1257/jel.20181361)). Keep population identification, estimation, causal interpretation, and statistical inference separate.

Architecture: reuse FinDist and BinaryInstrumentData where relevant, with potential-outcomes models connected through explicit observed-data maps. Audit existing probability API before extracting total expectation or support-congruence helpers. Do not presume a shared IV layer is approved.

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
| Relaxed exclusion restrictions always yield intervals | A disconnected violation set can yield a disconnected sharp identified set; use the #400 finite two-point example, not an unsupported claim about arbitrary relaxation. |

Do not turn counterexamples into blanket claims in the opposite direction. Name the precise proposition refuted, the assumptions satisfied or violated, and the domain of the conclusion.

## Selection and execution cadence

Before proposing the next contribution: check current upstream policies, open issues/PRs, actual reviewer decisions, dependencies, and available Lean execution. Prioritize completing already coordinated contributions over expanding the backlog. A candidate with an existing author or unresolved design question requires coordination rather than competition.

For each selected task, record: source theorem and stable citation; intended specialization; existing APIs and imports; precise theorem statement and weakest assumptions; one meaningful application and relevant boundary case; placement and migration implications; proof and CI evidence on exact SHA; unresolved review questions. Keep status in the relevant GitHub issue or PR, not stale duplicated status in this file.

Update this roadmap when a research direction, useful dependency, or durable insight changes. Keep it separate from code and never merge the context branch into upstream contribution branches.
