# MathEconLib — contributor playbook (fork-only)

Last updated: 2026-12-03

This is our working guidance for AI-assisted and human contributions to MathEconLib. It is not upstream policy or maintainer approval. Read the current upstream `CONTRIBUTING.md`, `DESIGN.md`, issue discussion, and relevant source before every contribution; those take precedence.

**Keep this file off upstream PR branches.** The canonical copy lives on `Svyable/matheconlib:context`. Read it explicitly at session start. This branch contains only contributor knowledge files, including this playbook and [research.md](research.md), and is maintained independently of code; never synchronize it with upstream or fork main. The previous notes branch is retained as an archive. The initial context snapshot retains historical Git ancestry because the available GitHub connector requires a parent commit; a future orphan migration is optional and must not discard the notes. Never merge or cherry-pick this notes branch into a contribution branch. This is a public fork: record technical guidance only, not private information, credentials, or unpublished personal correspondence.

## Upstream policy: mandatory session preflight

Read the current versions from upstream before planning or editing, not just these notes:

- [DESIGN.md](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md): P1–P8 and M1–M5.
- [CONTRIBUTING.md](https://github.com/matheconlib/matheconlib/blob/main/CONTRIBUTING.md): authoring, placement, names, pins, verification and review gates.
- [REVIEWING.md](https://github.com/matheconlib/matheconlib/blob/main/docs/REVIEWING.md): semantic review criteria and house review order.
- [TOOLING.md](https://github.com/matheconlib/matheconlib/blob/main/docs/TOOLING.md): search, reproduction and evidence procedures.

Record the actual upstream base and reviewed revision in working notes. These are living policies; the following operational summary reflects the December 2, 2026 read, not a replacement for upstream. Illustrative Lean fragments and pending design proposals are not necessarily implemented API or authorized migrations.

### P1–P8: design review before proof construction

| Principle | Our preflight question |
|---|---|
| P1 — minimally constitutive definitions | Does the definition admit exactly the intended economic objects, in both directions? Put regularity assumptions at the first theorem needing them. Name and document variants explicitly. |
| P2 — useful generalization | Does the abstraction support a second consumer, a genuinely shared theorem, simpler dependencies or a substantive intended application? Otherwise keep expressions local. Place theorems with their most useful existing definitions. |
| P3 — compose library primitives | Reuse Mathlib and MathEconLib, keep one integrated library across fields, make carrier types explicit parameters rather than fields, and avoid competing ambient instances. A mathematical synonym should not create a parallel definition and theorem family. |
| P4 — match representation to logical role | Separate selected data in `Type` from existence and properties in `Prop`. Use ordinary explicit economic predicates by default; typeclasses only for predictable automatic recovery. Do not migrate existing class APIs without design approval. |
| P5 — explicit representation changes | Use reusable transformations with identity/composition and evaluation laws when warranted. State what is preserved and lost; reflection needs its own hypotheses (e.g. admissible lifts, surjectivity or domination). Avoid transport-instance cycles. |
| P6 — total operations vs partial economic concepts | Guard division, nonintegrable Bochner integrals, conditioning on null events, density versions and pointwise vs a.e. beliefs. Prefer division-free or measure-level statements before quotient or density specializations. Never give a totalized junk value economic meaning. |
| P7 — usable interface | Show a representative caller via the documented public umbrella. Expose semantic contracts, not arbitrary projections or implementation unfolding. Choose simp normal forms deliberately and account for elaboration, instance search and proof cost. |
| P8 — validation | Apply the named theorem to concrete data with all hypotheses discharged; for major shared foundations, seek a standard and a materially different client. Include informative countermodels and cross-check an independent formula where available. |

### M1–M5: economic-model review

| Principle | Our preflight question |
|---|---|
| M1 — family vs instance | Which parameters, participants, institutions, beliefs, rules and candidates vary independently? Keep these distinct where useful; a small specialization need not anticipate every extension. |
| M2 — explicit economic framework | State timing/information, true types vs observations/reports/actions, feasibility, deviations, transfers/sign, randomization, tie-breaking, participation and outside options when relevant. Document scope and departures from the cited model. |
| M3 — solution vs existence vs selection vs algorithm | Define the solution independently of a selected witness or algorithm. Prove existence/uniqueness separately; disclose selection dependence. A universal conditional theorem is not an existence proof. |
| M4 — implementation correctness | Give an interpretation of computational representations and prove their agreement with the mathematical specification. Distinguish exact, grid-restricted and approximate results; give an actual error bound when claimed. Classical choice is not executable computation. |
| M5 — auditable instances | Separate inputs, assumptions and proved conclusions. State provenance of data/parameters and actual quantifier scope. A verified model does not establish that its assumptions fit real markets. |

Apply these checks relative to the declared scope: not every leaf example requires a new shared carrier or two elaborate examples. In #416, for instance, the absorbing zero fixed point, selected positive steady-state branch, existence, and Golden Rule comparison must remain distinct; no convergence, lifetime welfare or general production-function result follows from the proposed fixed-point calculation.

### Authoring and review contract

- Follow Mathlib style/naming, upstream namespace conventions and copyright/Authors headers (preserve existing authors; credit ports). ForMathlib is for economics-independent mathematics missing in the pinned Mathlib; economic semantics belong in topic modules. Core never imports examples/tests; tests import the canonical worked development. Keep paper-specific work downstream if no shared library client warrants a port.
- Names and binder names as well as statements are API. New layers pin public contracts through their documented umbrella alone; established contracts in `ApiStability.lean` are not to be edited around a failing proof. If a change is approved, declaration and pin move together and the PR describes the reason.
- Review in upstream order: (1) compare statements and docstrings to the paper; (2) audit load-bearing assumptions and construct witnesses/countermodels; (3) justify abstractions; (4) sweep existing APIs and import direction; (5) check theorem applications; (6) inspect machine evidence and warnings; (7) verify docs and attribution. Incorrect docstrings about assumptions are blockers too.
- Separate blockers, optional improvements and future redesigns. Give grounded file/line evidence and compile checkable claims at the exact reviewed SHA before asserting them. Do not treat a plausible proof, a proposed ruling, or an old CI result as a verified fact. Humans own maintainer decisions and verdicts. For stacks, record systemic feedback once and attribute blockers to the PR that owns them.
- Use the documented lean-lsp-mcp/Loogle/LeanSearch and community prior-art searches where available. Search the pinned Mathlib and project APIs, not only latest online Mathlib. If CI did not run, reproduce the exact SHA locally when possible. Check diffs for escape hatches, broad imports, `nolint`, linter options and heartbeat overrides; narrow and justify any necessary suppression.
- For toolchain upgrades only, keep `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` aligned, restore matching cache, and keep unrelated features separate. Respect maintainer review and integration/merge-queue rules rather than treating fork CI as permission to merge.

## Econometrics coordination — maintainer direction (2026-12-04 Chicago time)

[Bo's public request on #419](https://github.com/matheconlib/matheconlib/pull/419#issuecomment-7393910486) is to hold off on starting new econometrics PRs until the incoming econometrics lead has set priorities. Maintain and respond to review of existing PRs; do not initiate new econometrics implementation branches, PRs, or issues as a workaround. Keep prospective mathematical ideas in research.md, not upstream, until the lead agrees on scope and ownership. His [population-law observation](https://github.com/matheconlib/matheconlib/pull/419#pullrequestreview-6199621509) is explicitly non-blocking and leaves whether to pursue it and placement to that lead. Do not treat a reviewer suggestion as authorization or a green CI run as maintainer approval.

## Research philosophy

Aim for work a practicing economist would find rigorous and a Lean maintainer would find economical, readable, and useful. Build foundations, then connect them to modern research. Basic is good when it supplies a missing reusable dependency; basic is not the ceiling.

- Favor mathematical reach and downstream value over prestige, novelty for its own sake, or declaration counts.
- Think in three tiers: classical foundations → modern published extensions → contemporary/frontier applications. A rough portfolio preference is 50% foundation, 35% modern published work, 15% frontier; this is a heuristic, not a quota.
- For each foundational theorem, identify a plausible downstream research client. Build the next layer as a separate, bounded contribution when the dependency and design are ready.
- Read the actual paper and distinguish its theorem, our specialization, assumptions, and omissions. Provide real DOI or stable source links, section/theorem numbers where available, and preserve credit for ported proofs. Verify bibliographic details before publication. Never claim original economic theory, complete formalization of a paper, or empirical evidence from a small mathematical example.
- Choose issues that match the library's current needs; do not duplicate contributors' work or rush to submit many unverified PRs.

## Candidate research directions (not commitments)

The detailed, evolving research pipeline lives in [research.md](research.md). Read it when selecting or scoping contributions; keep this file focused on durable operating principles.

**Robust econometrics:** Wald (1940) → Conley, Hansen & Rossi (2012), *Plausibly Exogenous* (DOI 10.1162/REST_a_00139) → arbitrary admissible exclusion sets → a scoped specialization of Masten & Poirier (2021), *Salvaging Falsified Instrumental Variable Models* → vector moment restrictions and falsification/breakdown frontiers. Read Tamer (2010), *Partial Identification in Econometrics*, and Lewbel (2019), *The Identification Zoo* (DOI 10.1257/jel.20181361), for terminology; keep weak-IV inference separate from population identification.

**Growth and modern macroeconomics:** Solow (1956), DOI 10.2307/1884513, and Phelps (1961), *The Golden Rule of Accumulation*, → technological progress and productivity → Bloom et al. (2020), *Are Ideas Getting Harder to Find?* (DOI 10.1257/aer.20180338) → task-based automation and Acemoglu's *The Simple Macroeconomics of AI* (DOI 10.1093/epolic/eiae042). Investigate contemporary AI-growth and bottleneck papers as separately reviewed, well-specified follow-ups; distinguish working papers from peer-reviewed results.

**Allocation/productivity:** Hsieh & Klenow (2009), *Misallocation and Manufacturing TFP in China and India* (DOI 10.1162/qjec.2009.124.4.1403), motivates a small two-producer allocation example, then more realistic models only when reusable interfaces exist.

These directions are research leads, not assertions that the listed papers have been formalized. Recheck existing roadmap, dependencies, claims, and maintainer interest before starting.

## Issue selection and coordination

1. Inspect current upstream main, open/closed issues, active PRs, review discussions, and contributor claims. Use the relevant roadmap; do not compete with invited or active authors. Record uncertainty if a search is incomplete.
2. For foundations, shared abstractions, public representations, or cross-layer imports, obtain design agreement first. Leaf examples can go straight to a PR where upstream policy permits. Respect issue-specific sequencing even for leaf examples.
3. Prefer a short-lived contribution branch based on current upstream main. If dependent, document the parent SHA and PR; follow upstream stacked-PR policy and do not mix unrelated changes. After a parent squash merge, replay only the child diff and revalidate.
4. Work in small coherent commits. Keep this playbook, private notes, caches, generated bytecode and local tooling out of upstream diffs. Do not edit CI or proof gates to make a failing proof pass.
5. When an issue is blocked by ownership, design agreement, build access, or parent merge, do not treat that as approval. Coordinate; a fork-only prototype may be prepared when appropriate, but do not label it verified or ready.

## Proof design: anticipate maintainer feedback

- Read the canonical declarations and Mathlib APIs first. Use existing carriers, ordinary set operations, standard predicates, and existing linearity/order results. Prefer one canonical proof with specializations over duplicated arguments.
- State weakest valid hypotheses; distinguish constitutive model conditions from conditions needed by a theorem. Do not generalize purely because it is possible. A generalization should simplify proofs or enable an actual downstream client.
- Preserve existing declaration names, binders, hypotheses and conclusions. If an API change is required, follow design review; never change stability pins simply to silence errors.
- Define economic concepts structurally rather than by the formula we want to prove. Prove both necessity and constructive sufficiency for sharp identified sets. Show how model restrictions and observables imply the conclusion; distinguish identification from estimation, inference, causal interpretation, and empirical credibility.
- Treat all edge cases seriously: empty or universal sets, zero first stage, negative bounds, sign/orientation changes, singleton and disconnected sets, zero saving/capital, nonattainment, ties, and null events when relevant. Avoid division without a nonzero hypothesis or using Lean's totalized operations to mask economic invalidity.
- Prefer concise meaningful names, private one-use helpers, small imports, and the appropriate existing namespace. Avoid additional public aliases, helper theorems, or core layers without a client. Reuse preimage identities, expectation linearity and standard interval lemmas rather than hand-reproving them.
- Public import tests should reach the documented umbrella alone where possible. Pin generic signatures at their actual algebraic generality, not just real-valued instances. Keep core, examples and tests in their proper dependency direction. A pin is not a checked economic application: construct a concrete model, prove joint assumptions, and apply the actual theorem.
- Include positive and negative regression cases that distinguish the intended economic meaning from a superficially similar false claim. Keep documentation faithful to exact theorem scope.

## Lessons from PR #380 and issue #400

- Probability conditional-expectation lemmas should be pinned through `MathEconLib`, including the constant-on-event lemma and module-valued signatures `[AddCommMonoid V] [Module ℝ V]`. Keep econometrics example pins separate.
- Exact exclusion identifies the Wald slope only with nonzero first stage. At zero first stage, the reduced form can be compatible with every slope or with none.
- The identified set depends on observable contrasts; changing a state-space representation is harmless only insofar as relevant moments are preserved.
- Use `expect_add`, `expect_const`, `expect_smul`, standard `Set.Icc_subset_Iio_iff` / `Set.Icc_subset_Ioi_iff`, and shared uniform event-mass lemmas where appropriate. Use `Function.Surjective` for the two-group condition; keep one-use cardinality facts private.
- For arbitrary residual support, start with structural existence and the affine preimage theorem (no division). Symmetric bounds are a specialization, even for negative bounds. For asymmetric support, instrument relabeling must negate the support as well as the contrasts. Include the disconnected support example to avoid implicitly taking a convex hull.
- Population identification and numerical bootstrap illustrations are distinct; no confidence-set or weak-instrument inference guarantee follows merely from the identified-set formula.
- A recorded design comment or committed branch is not a merged or mechanically checked contribution. Check issue #400 and PR #380 live rather than relying on stale notes.

## Verification and review gate

From a fresh, correctly pinned checkout, follow upstream instructions. At minimum:

```sh
lake exe cache get  # when needed
git add path/to/NewFile.lean  # only if adding a Lean file; use actual paths
bash scripts/update-imports.sh
bash scripts/update-imports.sh --check
# Run the current header check specified by upstream CI
lake build
python3 scripts/check-proof-integrity.py
git diff --check
```

Run relevant focused regression tests (including numerical tests if present). Ensure no new compiler/linter warnings where practical, no `sorry`, `admit`, `native_decide`, forbidden axioms, or unjustified suppressions. Review the actual diff and tracked files; check both umbrella imports and public API pins. Inspect compiled-declaration and anonymous-example audit results per current upstream policy. The permitted axiom set is exactly `propext`, `Classical.choice`, and `Quot.sound`; inspect `.lake/proof-integrity/report.json` and CI's proof-integrity artifact. Commit regenerated root imports where applicable. Warning-count comparisons are informational, but avoid new warnings or explain them. The standalone checker and merge-queue perform the full source audit. Record exact commit, pinned toolchain, actual commands, exit/results, CI run/job URLs and limitations.

- CI `action_required`, skipped, pending, or a workflow with no jobs is not a pass. Distinguish source review, local compilation, upstream CI, integration/merge-queue verification, and maintainer acceptance.
- If Lean is unavailable, explicitly say which checks were not run. Do not present a mathematical proof sketch or source scan as machine verification. Do not fabricate results.
- Verify the exact final head after any conflict resolution or new commit. Check actual jobs, not just a historical green run. Do not approve/merge on behalf of reviewers or close their threads without appropriate authorization.
- Leave concise, factual PR descriptions: before/after, theorem scope, source references, tested assumptions, actual checks, and any unresolved decisions. Update when the base or proof changes. Prefer a substantive response to review over speculative follow-up comments.

## How to use these notes without polluting PRs

From a contribution checkout, fetch and read the notes without switching or merging branches:

```sh
git fetch origin context
git show FETCH_HEAD:CLAUDE.md
git show FETCH_HEAD:research.md
```

Here `origin` must refer to the Svyable fork. Alternatively, use the canonical GitHub file URL in an agent session. For Claude Code, a local ignored `CLAUDE.local.md` or personal project memory may reference these notes after checking local ignore rules; do not assume any particular agent automatically loads files from another branch. Never commit local instructions to a topic branch. Verify the PR file list before submission.

Update this playbook when there is a durable new lesson, not every status change. Treat it as a living research and verification guide.
