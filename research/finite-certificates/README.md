# Finite policy and auction certificates

These arguments stand on their own. The MDP occupancy reduction and the general auction
cut theorem below are written proofs. The companion code checks the examples and
implements the auction alternative in exact rational arithmetic. The Lean theorem
`OneBudget.two_policies` proves the finite lottery step using a supporting price.

## What Lean checks

| Module in MathEconLibExamples | Result |
|---|---|
| [JointIVBounds](../../MathEconLibExamples/Econometrics/JointIVBounds.lean) | Simultaneous moment inequalities and the entire identified set for a [worked binary table](../joint-iv/README.md) |
| [BrierGarbling](../../MathEconLibExamples/Decision/BrierGarbling.lean) | Exact optimal reward loss and posterior preservation on all positive-probability signal pairs |
| [OneBudget](../../MathEconLibExamples/DynamicProgramming/OneBudget.lean) | Two-point support for a lottery over a finite policy menu |
| [OfflineSupport](../../MathEconLibExamples/DynamicProgramming/OfflineSupport.lean) | Coverage identity, sharp bounded-mean interval, two-step clipping failure |
| [CycleRepair](../../MathEconLibExamples/RevealedPreference/CycleRepair.lean) | GARP on retained observations and the strict cycle hitting problem have the same feasible deletions and a common minimum for any natural-valued cost |
| [InterimCuts](../../MathEconLibExamples/Auction/InterimCuts.lean) | Every implementing allocation satisfies all joint-law cuts. A violated cut proves impossibility |
| [AssignmentPrices](../../MathEconLibExamples/Matching/AssignmentPrices.lean) | Exact slack decomposition, bounds on reassignment gains and sharpness with a tight witness |
| [CappedExecution](../../MathEconLibExamples/Finance/CappedExecution.lean) | Existence and uniqueness, a squared-error certificate and a two-bucket loss from uniform slicing |
| [OccupancyError](../../MathEconLibExamples/DynamicProgramming/OccupancyError.lean) | Exact flow identity, weighted residual bound, independent selection and a coupled counterexample |

## A single expected-cost constraint

Let there be finitely many states, nonempty finite action sets, a fixed initial law
μ and a common discount factor 0 ≤ β < 1. Transition rows are stochastic.
Rewards and costs are expected one-period quantities, additive with this discount.
The budget is on the expected discounted sum. Assume at least one feasible policy.
An optimal policy can randomize once, before seeing the initial state, over at most
two deterministic stationary policies.

For any history-dependent randomized policy let x(s,a) be its expected discounted
number of visits to (s,a). Splitting off time zero gives the equations

$$
x\ge0,\qquad
\sum_a x(j,a)=\mu_j+\beta\sum_{s,a}P(j\mid s,a)x(s,a).
$$

Both objectives are linear in x. Conversely, choose each action in proportion to
its occupancy at that state and choose any available action at states of zero mass.
The state masses solve the discounted flow equation of this stationary policy.
The solution is unique since multiplication of signed row vectors by a stochastic
matrix contracts the 1-norm weakly and β is strictly below one. Thus every such
x comes from a policy. Summing the equations gives total mass 1/(1−β), so the
nonempty feasible polytope before imposing the budget is bounded.

At a vertex let m be the number of states of positive mass. In a zero-mass
state's row, nonnegativity forces every coefficient on a positive column to vanish
(including when β=0). Thus the matrix on the positive columns has rank at most m.
More than m positive columns would permit opposite small perturbations in the
null space, contradicting extremality. Each occupied state therefore has exactly
one positive action. Arbitrary deterministic choices on the rest complete a
deterministic stationary policy.

Now express x as a convex combination of vertex occupancies. Optimize the mixture
weights subject to normalization and the one budget inequality. At a vertex of
this weight polytope, three or more positive weights admit a nonzero perturbation
preserving both their sum and their cost. Small moves of both signs stay feasible.
Hence a maximizing vertex uses at most two policies. If the budget is slack, one
suffices at that vertex. Drawing the policy once realizes the required convex
combination, including its expected cost.

**Strict example.** One state, β=1/2, budget 1. The safe action costs and earns
zero. The active action costs 2 and earns 4. Among stationary deterministic
policies only safe is feasible. Activating forever with probability 1/4 gives
cost 1 and reward 2, optimal because every policy earns twice its cost.
For a comparison with *all* deterministic history policies, use instead a
one-decision state moving deterministically to an absorbing zero state, with
the same action payoffs and budget. No deterministic plan can afford activation.
A fair initial coin attains reward 2. This distinction matters because delaying
activation can replicate a lottery in the recurrent example.

## A joint-law cut test for single-item auctions

Let p(t) be the given finite joint law. Use only its positive-mass profiles.
For each bidder type u=(i,a) of positive marginal mass let d(u)=Pr(tᵢ=a)xᵢ(a)
be its demanded ex ante allocation mass. An allocation can leave the item unsold.
The necessary and sufficient conditions, in addition to 0 ≤ xᵢ(a) ≤ 1, are

$$
\sum_{u\in U} d(u)\ \le\ \sum_{t:\,\exists i,\ (i,t_i)\in U}p(t)
\quad\text{for every set of bidder types }U.
$$

Connect the source to type u with capacity d(u), each type to its compatible
profiles with capacity 1+Σd, and each profile to the sink with capacity p(t).
An implementing allocation routes the required mass. Conversely, if all source
arcs saturate, divide each type-to-profile flow by that profile's probability.
The sink capacities enforce ex post feasibility and type conservation gives
the interim equations. A minimum cut cannot cross a compatible arc, since
cutting all source arcs costs less. For source-side types U its cheapest
profile side consists of exactly their neighboring profiles. The resulting
capacity is the demand outside U plus the right-hand side above. Max-flow
min-cut now gives the equivalence. On a shortfall the final residual reachability
set returns a violated U. The code independently checks every returned witness.

**Correlation control.** Two bidders have binary types with Pr(00)=Pr(11)=1/2.
Only high types demand positive interim allocation, each 3/4. Their combined
demand is 3/4 while the probability of at least one high type is 1/2.
Independent marginals would give 3/4 and incorrectly accept this proposal.
With the correlated law and high-type demands 1/2 each, split the item evenly
at 11 and leave it unsold at 00. A second test compares the flow result with
all 16 cuts at each of 81 target vectors on an asymmetric joint law.

## Statewise robust policy bounds

Fix a policy, a reward vector r, a candidate value v, initial law μ and a discount
0 ≤ β < 1. Each state has a nonempty compact set of transition rows. For an
admissible model P, let Vᴾ be its policy value and dᴾ its discounted state visits.
Both exist by geometric convergence. The flow equation gives

$$
\mu(V^P-v)=\sum_s d^P_s\,[r_s+\beta P_s v-v_s].
$$

If the absolute residual of each allowed row at s is at most e(s), the absolute
initial error is at most dᴾ·e. The same statement holds for the worst admissible
model with its own occupancy, or uniformly with supₚ dᴾ·e. A nominal occupancy
need not suffice. Since total occupancy is 1/(1−β), this refines the usual
maximum-error estimate. The Lean module proves the identity and bound from
supplied flow and value certificates.

For rectangular uncertainty, the map taking v to r plus β times the row minima
is a contraction in the supremum norm. Its fixed point w admits simultaneous
minimizing rows by compactness and independent selection. For their matrix P*,
w=Vᴾ*. For every other model Q, w≤r+βQw. Iteration and contraction give w≤Vᑫ,
so the robust value is attained by P*. This proves the statewise bound at
the robust value with dᴾ*. The contraction and fixed-point argument here is
written. The Lean row selection theorem takes attainment as an input.

**Coupled control.** Take good and bad states, rewards (1,0), uniform start
and β=1/2. Let the two good-state probabilities be θ and 1−θ. For every common
θ in [0,1], uniformity is preserved, giving value 1 from the initial law.
Independent row choices give worst and best values 1/2 and 3/2. The worst
requires θ=0 and θ=1 simultaneously. The error bound for each actual model
survives coupling. Simultaneous attainment of the row minima fails.

## Replay

```sh
lake build MathEconLibExamples
lake env python3 research/finite-certificates/audit.py
python3 -B -m unittest discover -s research/joint-iv
python3 -B -m unittest discover -s research/finite-certificates
```
