# Lean proof patterns — reusable, revision-grounded

7 December 2026. Personal contributor lab, not a production module or upstream policy. Treat these as search/diagnostic recipes; check signatures at the actual target pin. Do not paste duplicate public lemmas into MathEconLib. AI-assisted.

## 1. Preserve the expression head before rewriting probability masses

Recurring failure: general simp changes FinDist.pmf to its function coercion before mixture_pmf or a named equality can match. Example: [failed signal run](https://github.com/Svyable/matheconlib/actions/runs/47958121667) at the zero-prior branch produced the goal `μ a = 0 ∨ P a b = 0` despite a hypothesis `μ.pmf a = 0`.

Use the narrow rewrite `rw [hμ, zero_mul]` when the mass is known zero; [repair](https://github.com/Svyable/matheconlib/commit/3b795780592eaa7db6e5f8dd1d6e70b03d28333b) awaiting CI. For numerical mixture calculations, restore the canonical expression with `← FinDist.pmf_eq_coe` before `mixture_pmf` and `pure_pmf` (verified [employment/flip run](https://github.com/Svyable/matheconlib/actions/runs/47932021297)). Prefer explicit `rw` and `simp only` when a proof depends on the head symbol. No blanket simp suppression.

## 2. Transport through canonical representations instead of reproving algebra

At Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, [#492](https://github.com/matheconlib/matheconlib/pull/492) verified inverse/injectivity of FinDist.toPMF and preservation of pure/bind. For finite point-mass and composition identities, apply toPMF_injective, rewrite toPMF_finMixture/toPMF_pure, then use PMF.pure_bind, PMF.bind_pure, PMF.bind_bind. Full CI [47824910357](https://github.com/matheconlib/matheconlib/actions/runs/47824910357). Retain existing finite signatures and import paths; do not refactor #473 until both parents land and placement is agreed.

The same representation makes finite stationarity equivalent to Kernel.Invariant, using toMeasure_finMixture and PMF.toMeasure_injective. This needs measurable singletons on the state space for the reverse implication. General heterogeneous application does not need measurable singletons on the destination. [Proof client and absorbing/nonstationary witnesses](https://github.com/Svyable/matheconlib/commit/30a0d9cfd0b53f2bc3bbe22c13b40306c0f82815), [build and integrity passed](https://github.com/matheconlib/matheconlib/actions/runs/47958083637/job/147113202595); docs pending at inspection. No extra public stationarity carrier.

PMF.mem_support_bind_iff also supplies signal reachability. Test both null-factor directions, never assume full support. [Fork draft #9](https://github.com/Svyable/matheconlib/pull/9) still awaiting complete build after the zero-prior rewrite repair; do not label its entire proof verified.

## 3. Real norms and absolute values: choose the normal form deliberately

For LipschitzWith.of_dist_le_mul, simplify dist_eq_norm and Real.norm_eq_abs explicitly on real outputs; keep the norm on a finite function input, since norm_le_pi_norm supplies the coordinate bound. An attempted combination of Real.dist_eq and dist_eq_norm in [failed run](https://github.com/Svyable/matheconlib/actions/runs/47957570415) left a real norm where the row theorem gave an absolute value. The explicit normal form in [620f245](https://github.com/Svyable/matheconlib/commit/620f2451b2c058892738e6041e88424e0a8968c3) passed the Lean build in [47958259746](https://github.com/Svyable/matheconlib/actions/runs/47958259746); full integrity/docs not yet complete at inspection.

Shared continuation bound: use FinDist.abs_expect_sub_le_of_forall (#472), coordinate norm bound, nonnegative multiplication. Use Mathlib LipschitzWith.const_max for stop/continue; use #494's fixed-menu supremum bound for many actions; ContractingWith for fixed points. Test deterministic one-state continuation at 1 and 0 to attain β, and β=1 where every nonnegative constant is fixed. These tests compiled in the same run. No separate public contraction or policy carrier.

## 4. Specialize higher-order rewrite arguments explicitly

The Mathlib-only stationary-law proof averages finite trajectories. A generic `rw [telescope]` failed to infer the function, although the displayed goal was mathematically identical. Use `rw [telescope (fun k => (trajectory P μ k).pmf j) (n + 1)]`. The [repair](https://github.com/Svyable/matheconlib/commit/b966a0a18a3f5a13c955274c9af698fb4daeb87f) passed [47956607157](https://github.com/Svyable/matheconlib/actions/runs/47956607157), with only propext, Classical.choice, Quot.sound. No Tau Ceti dependency.

For migrations, inspect exact theorem argument lists and aliases (e.g. continuous_finsetSum, explicit isCompact_stdSimplex ℝ S). Don't equate same Lean version with same dependency closure. The independent [cross-pin matrix](https://github.com/Svyable/matheconlib/actions/runs/47960063965) checks the unchanged proof at the old v4.35.0 baseline and proposed v4.36.0 upgrade; both jobs pending at inspection. The original v4.36.0 proof is already verified.

## 5. Evidence and review gates

Use existing upstream CI, do not invent independent approval. Record exact head, build, named integrity checks, warning comparison and docs separately. A superseded run is not a full pass. A failed proof can print sorryAx from elaboration; do not attribute it to a dependency without isolating the declaration. Countermodels should exercise the hypothesis that matters, not just construct an input. Keep experiments in fork branches, respect maintainer design scope, and use pinned formalizer credit.

[Reviewing rules](https://github.com/matheconlib/matheconlib/blob/main/docs/REVIEWING.md) · [Tau Ceti decision record](https://github.com/Svyable/matheconlib/blob/1d8cd4620ff7897091996013e428ff561faaef97/contributor-lab/TAU-CETI-490.md) · [Robert Kirkby's LeanEconomics Bellman proof](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Bellman.lean#L71-L79).
