# Joint information design with ordered uncertainty

Start with `JointDesign.html` for a worked example. Run `python3 solve.py` for an exact rational certificate or pass a case file. Run `python3 test_solver.py` for the solver tests. Python 3.10 or newer suffices. The optional `python3 check_display.py` compares the JavaScript arithmetic with the solver using Node and a minimal DOM. The Python optimizer is separate from the Lean proof.

## Who moves when

A planner chooses a lottery over complete designs. Nature knows the lottery and chooses a distribution on a finite preorder of layers. It cannot condition on the draw. A design consists of a feature bundle, one real threshold per coordinate and a decoder from a binary report to an action. The report is positive exactly when every coordinate meets its threshold. A separately specified probability law governs the finite states. The actions and bundles form nonempty finite sets. The coordinate set is finite and may be empty. The state and layer sets are finite and nonempty. The uncertainty set allows zero masses, incomparable priorities and tied priorities.

Write $p_i\ge p_j$ whenever $i\preceq j$. For any nonempty lower set $S$, let $u_S$ be uniform on $S$. Let $C_d(\ell)$ be the cost of design $d$ on layer $\ell$. Costs may depend arbitrarily on the bundle and the action assigned to each state. A price depending on a threshold's exact numerical value would invalidate the reduction.

## Two different benchmarks

**Loss relative to informed action.** In layer $\ell$ and state $i$, let $f_{\ell i}$ be an informed action, $w_{\ell i}\ge0$ the stake and $U_{\ell i}(a)$ an unknown payoff. Require $0\le U_{\ell i}(f_{\ell i})-U_{\ell i}(a)\le w_{\ell i}$ for every action. Pay the bundle cost $c_d$ once. With state law $\mu$ the worst table gives

$$C_d(\ell)=c_d+\sum_i \mu_i w_{\ell i}\mathbf 1\{d(i)\ne f_{\ell i}\}.$$

The table giving zero to the informed action and $-w$ to each other action works simultaneously for every design. Thus the planner need not know the full payoff table. The worst guarantee is sharp over this family of tables. Individual known tables can have much smaller losses. The theorem allows ties, zero stakes and negative bundle prices.

**Regret relative to the best feasible design after learning the prior.** Here the layer costs are fixed. Define $B(p)=\min_d p\cdot C_d$. A designer who learns the prior can revise the whole design before seeing the state. Let $r$ be a probability law over nonempty lower sets, $\bar p=\sum_S r_S u_S$. Then

$$\min_q\max_{p\ \mathrm{antitone}}\left(\sum_d q_d p\cdot C_d-B(p)\right)
=\max_r\left[B(\bar p)-\sum_S r_S B(u_S)\right].$$

All distributions in the display have unit mass. Both optima are attained. A single known prior admits a best pure design with zero regret. Consequently when the value is positive, no single prior supplies the universal regret lower bound. A mixture of prior-specific tests does. For each *given* lottery, one test suffices to witness at least the value. The dependence on the lottery matters. The regret theorem does not assert that one penalty table maximizes regret over unknown utilities.

## Proof and declaration map

1. Replace each threshold by the least observed score above or equal to it, or the column maximum plus one if none exist. This preserves every gate, including ties. Thus $|F|(|I|+1)^{|J|}|A|^2$ is a finite upper bound on the number of candidate designs. Duplicates are harmless. See `SharedGate.exactGrid` and `Recovery.JointScreen.replace`.
2. For each fixed rival, the difference is affine in the prior. The earlier `Recovery.LayerRegret.robust_iff` reduces such inequalities to uniform lower-set tests. It follows from subtracting the smallest positive mass on the support repeatedly. No irredundancy claim is needed.
3. Form the finite loss matrix $M_{dS}=u_S\cdot C_d$. Apply Mathlib's Sion theorem on the two MEL finite-distribution simplices. The row and column optimality inequalities give a matching lower and upper bound. For loss, average nature's columns into the antitone prior $\bar p$. This prior and the common penalty table force the lower bound against every finite lottery over real thresholds. See `Recovery.OrderedDesign.fixed` and `Recovery.JointScreen.sharp`.
4. For regret, subtract $B(u_S)$ from every entry of column $S$. For a fixed column lottery the best row costs $B(\bar p)-\sum_S r_SB(u_S)$. The same saddle argument proves the identity. See `Recovery.Adaptation.identity`. The final client `Recovery.JointValue.joint` transfers the optimizing lottery and the lower witness to arbitrary real thresholds. `Recovery.JointScreen.regret` supplies the alternative joint distribution over rival and test.
5. `Recovery.SensorPrice` uses the earlier `Recovery.FeatureChoice.unique_mix` to analyze real mixture probabilities at varying prices. `TwoSensors.lean` is an independent integer certificate for the complete eight-plan rational example.

## Exact two-sensor example

The three equally probable states target actions $(1,0,0)$. Sensor X reads $(1,1,0)$ and costs $c$. Sensor Y reads $(1,0,1)$ and is free. The row stakes are $(12,0,3)$ and $(12,9,0)$. The first layer has probability $p\in[1/2,1]$. Threshold 1 followed by identity decoding yields costs $C_X=c+3(1-p)$ and $C_Y=p$. Always accepting weakly increases mistakes. Rejecting the eligible state costs at least 4. Each sensor has only two scores, hence only four possible action pairs. Threshold 1 implements them all.

For $0\le c<1$, let $x$ be the probability of X. Worst loss is the maximum of $1-(1-c)x$ and $1/2+(1+c)x$. Worst regret is the maximum of $(1-c)(1-x)$ and $(1+c)x$. The first equalizes at $x=1/4$, the second at $x=(1-c)/2$. The respective minima are $(3+c)/4$ and $(1-c^2)/2$. The endpoint tests are sharp because the loss is affine and regret is a maximum of affine functions.

At $c=1/4$, the following rows correspond to the two identity policies.

| Design | Layer 1 | Layer 2 | First alone | Equal weights |
|---|---:|---:|---:|---:|
| X | 1/4 | 13/4 | 1/4 | 7/4 |
| Y | 1 | 0 | 1 | 1/2 |

The best deterministic worst loss is 1 and the lottery value is 13/16. The best deterministic worst regret is 3/4 and the lottery value is 15/32. A dual law mixing the first-only test with probability 5/8 and the equal test with probability 3/8 has marginal $(13/16,3/16)$. Under the marginal, X and Y tie at 13/16. With the test revealed, expected cost is $5/8\times1/4+3/8\times1/2=11/32$. This explains the gap of 15/32. The standalone Lean proof clears denominators and represents a lottery by a nonempty list of tickets. The real-valued price proof works on the two reduced policies. The data-to-model correspondence is explicit here and checked numerically. These files do not claim that Lean parses JSON.

## Executable solver

Use zero-based priority edges [i,j] for $i\preceq j$. Edges need not be transitively closed. A cycle enforces tied masses. Use strings for fractions. Supply a rectangular score array for each bundle, one row per state. The solver uses binary actions and permits bundles of different widths. It enumerates thresholds, removes equivalent policies within a bundle and enumerates every nonempty lower set. It evaluates the penalty-table loss matrix and its column-centered regret version. It enumerates vertices independently for both players and checks the saddle inequalities exactly. Runtime grows combinatorially. This is suitable for small rational cases. It is not a statistically fitted model.

## Attribution and scope

* [Yu. I. Zhuravlev and A. F. Mukhamedgaliev, 1976](https://www.mathnet.ru/eng/zvmmf6057), pp. 1551–1558, especially §§2–4, motivate joint encoding, prediction and feature priorities. The payoff tables, uncertainty set, sensor game and timing here are modern modeling choices.
* [E. Miranda and S. Destercke, 2015](https://bellman.ciencias.uniovi.es/~emiranda/comparative-final.pdf) treat extreme distributions under comparative probability constraints.
* [P. D. Grünwald and A. P. Dawid, 2004](https://arxiv.org/pdf/math/0410076#page=52), equations (123)–(124), give the general expected regret and information identity, with earlier value-of-information work credited there. The finite lower-set application and Lean proofs are the contribution here. No historical or mathematical priority claim.
* [MathEconLib](https://github.com/matheconlib/matheconlib/tree/2c0d693ea541630ad2179f0624014a202db31c18) supplies Daniel Lyng and Sven Benson's FinDist infrastructure. The matrix adapter follows Arthur Freitas Ramos's finite minimax argument using Mathlib Sion directly. It works with two ordinary types instead of the strategic game's dependent profile and does not call the strategic-game theorem. Both APIs were inspected.
* The unchanged `SharedGate.lean` is from [fork head b9e21d2](https://github.com/Svyable/matheconlib/blob/b9e21d2b667e6d7e2c4bcff6e2ba610379153432/MathEconLibExamples/Decision/Recovery/SharedGate.lean). `FeaturePruning.lean` comes from [MEL #1986](https://github.com/matheconlib/matheconlib/pull/1986), commit cfc4b1c65249c73213e7b8b3a62919b265ff7a92, blob 1ba2d2138e4340ddf02e694a007360e2d56d0660. Its penalty and admissibility theorem are reused directly. `LayerRegret.lean` and `FeatureChoice.lean` are from the previous recovery. All four are dependencies excluded from new counts. See LICENSE.

## Verification

From the repository root run `bash research/joint-design/replay.sh` with Lean 4.36.0 and the pinned dependencies. The job checks the source revision, compiles the native modules with warnings fatal, audits public declarations and replays them. A combined import is also replayed from an empty kernel environment. The separate integer certificate receives an independent fresh replay. AI-assisted formalization. Run the small solver from this directory.
