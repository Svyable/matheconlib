# Contributor lab — readiness before contributions

Personal preparation only. Do not base economic contributions on this branch. Start from current upstream main; follow [DESIGN.md](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md), [CONTRIBUTING.md](https://github.com/matheconlib/matheconlib/blob/main/CONTRIBUTING.md), [REVIEWING.md](https://github.com/matheconlib/matheconlib/blob/main/docs/REVIEWING.md), [TOOLING.md](https://github.com/matheconlib/matheconlib/blob/main/docs/TOOLING.md) and [AGENTS.md](https://github.com/matheconlib/matheconlib/blob/main/AGENTS.md).

[#447](https://github.com/matheconlib/matheconlib/issues/447) is the economic queue (40/100 observed on 6 December); [#457](https://github.com/matheconlib/matheconlib/issues/457) is the proposed research framework. Existing contributor claims and approved designs take precedence. No automatic claiming, posting, outreach or upstream PRs.

## 1. Establish a real baseline

On an authorized machine with Git, Python 3, elan, network and adequate disk:

```sh
git clone --single-branch -b contribution-readiness https://github.com/Svyable/matheconlib.git mathecon-contributor-lab
git clone https://github.com/matheconlib/matheconlib.git mathecon-upstream
git -C mathecon-upstream fetch origin main
BASE=$(git -C mathecon-upstream rev-parse origin/main)
git -C mathecon-upstream checkout --detach "$BASE"
python3 mathecon-contributor-lab/contributor-lab/preflight.py \
  --repo mathecon-upstream --sha "$BASE" --out "evidence/baseline-$BASE" --cache-get
```

Run only in isolated checkouts without secrets. The wrapper checks the exact clean SHA, records toolchain/input hashes, runs upstream import checks, full build and proof-integrity checker, and captures logs, times and the proof-integrity report on success. It does not replace CI or certify economic semantics. Read current upstream policy before use, especially if toolchain or checks change. Measure a second warm run in a new evidence directory; do not optimize until a bottleneck is measured.

## 2. Reuse the existing stack

Use the signature index and download script from upstream AGENTS.md; verify its source revision, and use Lean source as authority. Start with ripgrep; evaluate local Loogle and lean-lsp-mcp for live goals, diagnostics and signature search on the actual pinned checkout. Validate each with a compiling isolated probe. Do not duplicate the upstream integrity checker, CI or tooling work in #255. Consider Comparator only for a demonstrated need under #457.

## 3. Parallel work lanes

| Lane | Output |
|---|---|
| Discovery | Pinned source theorem, proof, attribution/license, current claims and overlap |
| Economic specification | Source-to-target assumptions and conclusion, concrete client, counterexample |
| Lean feasibility | Existing carriers, minimal imports, compiled scratch probes and blockers |
| Independent review | Statement fidelity, minimality, exact file/line/commit evidence and integrity report |

Start with at most two independent preparation packets and one implementation lane only after relevant design agreement. Use isolated worktrees, disjoint file ownership and one pinned upstream base; refresh before upstream submission. No duplicate claims or competing public interfaces. Human contributor remains responsible for understanding the result and upstream communication.

## 4. Ready-to-cook packet template

- Topic/rank, date of claim and overlap check, linked issue/PR, coordination.
- Original paper/theorem, pinned upstream source declaration, author/license, proof status; discuss credit and collaboration before substantial adaptations.
- Source versus proposed target assumptions, conclusion, deviations and omitted results.
- Existing local/Mathlib APIs, minimal dependency closure, reuse/bridge/adapt/defer decision.
- Smallest economic client and boundary case; evidence plan.
- Design status, target/source SHAs, exact toolchain, verified evidence and gaps.

First packet candidates, not claims: Blackwell/Bellman and finite Markov stationarity using FinDist (#447/#457). Stop if work is claimed or coordination blocks it. Preparation is not permission to implement.

## 5. Readiness gates

- [ ] Real clean baseline and proof-integrity report.
- [ ] Cold/warm baseline timings and validated theorem/goal search probe.
- [ ] Two bounded candidate packets with claim/overlap and credit checks.
- [ ] Relevant design agreed before foundational work.
- [ ] Later: checked economic application/boundary, API pins, import checks, full build and integrity report at exact proposed commit, independent statement review.
- [ ] Later: small human-understood PR with attribution, AI disclosure and evidence; normal upstream CI/review.

Measure preparation time, time to first compiling probe, cold/warm runtime, failures, rework and accepted reusable results. Optimize reusable results per unit of effort, not PR volume or lines of Lean.

## Actual status (2026-12-06)

The session environment had no Lean/Lake/elan or github.com DNS access; the connected computer was offline. The wrapper passed Python syntax and synthetic Git/command fixtures (success, failed build, SHA mismatch, dirty checkout). No real Lean build, benchmark, economic proof, external registration or upstream PR performed. First unblock: authorized Lean execution environment with network access.

## 2026-12-07 update

GitHub Actions now provides actual Lean execution for isolated proof probes and project builds. See [Lean proof patterns](LEAN-PROOF-PATTERNS.md) for revision-grounded diagnostics, checked proof strategies and outstanding CI gates; [Tau Ceti evidence and decision record](https://github.com/Svyable/matheconlib/blob/1d8cd4620ff7897091996013e428ff561faaef97/contributor-lab/TAU-CETI-490.md) records the verified comparative stationarity experiments. The earlier local execution limitation remains; remote CI results are not local runs.
