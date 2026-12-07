# Finite Blackwell information order: proof and integration checkpoint

Design discussion: [MathEconLib #476](https://github.com/matheconlib/matheconlib/issues/476).
Destination baseline: [6795adb2](https://github.com/matheconlib/matheconlib/tree/6795adb2db3a7ee7295d4c6481c13b06a95d4527).
Status: proposed contracts and mathematical derivations, AI-assisted; no new Lean
declarations, compilation, axiom audit, or maintainer agreement claimed.

## Scope and representations

Use finite state, signal and action types S, Y, Z, A. Require nonempty A
when optimizing; use nonempty Z for the converse with action type Z. A
normalized prior pi : FinDist S and rows P : S -> FinDist Y describe an
experiment. A garbling M : Y -> FinDist Z gives the composition
G(s) = FinDist.finMixture (P s) M. No new probability carrier is needed.
The joint coordinate J_P(y,s) is pi(s) P(s,y). It remains defined when
the signal probability is zero. All economic payoffs may be negative.

For a payoff u : A -> S -> R, set

    H_P(y,a) = sum_s J_P(y,s) u(a,s)
    W_P(f)   = sum_y H_P(y,f(y))
    V_P      = sum_y max_a H_P(y,a).

Every deterministic response f : Y -> A satisfies W_P(f) <= V_P.
Finiteness and nonempty A yield an attaining action for each y;
choose one rule f and obtain equality. This is an economic payoff
characterization, not merely a numerical maximum formula.

A randomized response R : Y -> FinDist A gives
sum_y sum_a R(y,a) H_P(y,a) <= V_P: each inner sum is bounded by its
maximum because the row weights are nonnegative and sum to one.
Point-mass rows attain the bound. This optional bridge avoids conflating
the class of deterministic response rules with all available decision rules.

## Forward direction: minimal implementation

For each z and a,

    H_G(z,a)
      = sum_s pi(s) (sum_y P(s,y) M(y,z)) u(a,s)
      = sum_y M(y,z) H_P(y,a)
      <= sum_y M(y,z) max_b H_P(y,b).

Take the maximum over a and sum over z. Interchange the finite sums and
use sum_z M(y,z) = 1. This proves V_G <= V_P with no full-support or
strict-payoff assumption.

The no-information experiment has one signal; it is a garbling of P by
the Unit point mass. The perfect experiment has signal S and row
FinDist.pure s. Composing it with P yields P. Thus the same inequality
gives V_noInfo <= V_P <= V_perfect. Prove the corresponding value formulas
rather than reimplement a second decision optimization framework.

Possible placement: Decision/Information.lean after agreement.
Imports should be selected from FinDist.Basic, existing finite expectation
and finite maximization APIs as needed. Do not depend on a new Markov
carrier, stochastic game layer, or a conditional probability at null events.

## Converse: reuse a shared support theorem

The original source uses geometric separation directly. The destination
already proves a finite convex-mixture support characterization in
Probability/FinDist/ObservableMixture.lean. The following is an alternative
mathematical route, not yet a Lean proof.

Fix Q : S -> FinDist Z. Assume V_Q(u) <= V_P(u) for every u : Z -> S -> R.
Index a finite dictionary by deterministic maps f : Y -> Z; coordinates
are indexed by j = (z,s) : Z x S. Put

    d_f(z,s) = sum_y if f(y) = z then J_P(y,s) else 0
    q(z,s)   = J_Q(z,s).

For each weight w : Z x S -> R let u(z,s) = w(z,s). Then

    dot(w,q) = W_Q(id) <= V_Q(u) <= V_P(u)
             = W_P(f_w) = dot(w,d_f_w)

where f_w attains V_P(u). The direction of every inequality matters:
the identity on Q need not be optimal. Use
FiniteMixture.isMixture_iff_forall_exists_dot_ge to obtain a common
distribution mu : FinDist (Y -> Z) with q(j) = sum_f mu(f) d_f(j).

Construct the stochastic row M(y) as

    FinDist.finMixture mu (fun f => FinDist.pure (f y)).

Expansion, finite sum interchange and multiplication give

    J_Q(z,s)
      = sum_f mu(f) sum_y [f(y)=z] pi(s) P(s,y)
      = pi(s) sum_y P(s,y) sum_f mu(f) [f(y)=z]
      = pi(s) sum_y P(s,y) M(y,z).

Hence the weighted joint laws match. No independent-product
decomposition of arbitrary stochastic matrices is required in this
direction. For full-support pi, cancel pi(s) to obtain Q(s) = G(s)
coordinatewise. Without full support, equality is only guaranteed on
supported states. Conversely, weighted joint equality implies equal
decision values for every finite action type by the payoff definition;
the forward garbling theorem then implies dominance even without full
support. This gives a natural weighted equivalence first, and the usual
full-support Blackwell equivalence second.

The support theorem also isolates the expensive convex analysis in an
existing reusable module. Compare import footprint and proof complexity
against the direct source proof before deciding whether to expose any new
general-purpose lemma. Avoid an additional public stochastic-matrix
representation merely to copy the original proof.

## Acceptance and regression matrix

| Client | Exact expected conclusion | Failure caught |
| --- | --- | --- |
| Binary guessing, uniform prior, accuracy 4/5, independent flip 1/3 | garbled accuracy 3/5; decision values 4/5 and 3/5 | orientation or normalization error |
| No information / perfect information | 1/2 and 1 respectively for binary guessing | incorrect benchmark |
| Impossible signal | signal payoff identically zero | division by zero or invented posterior |
| Constant negative payoff -2 | every experiment has decision value -2 | implicit nonnegativity assumption |
| All actions tied | every response rule attains V | unjustified uniqueness |
| Zero-mass state | weighted converse still holds, global row equality can fail | missing full-support condition |

In the last row, take pi concentrated on false, P constant at false,
Q revealing the state. All utilities have the same value under P and Q;
P has identical rows but Q does not, so no garbling gives global equality.

Binary calculation: (4/5)(2/3) + (1/5)(1/3) = 3/5. Construct the
normalized rows and apply the public theorem, not only an arithmetic
identity. Test exact public signatures and the counterexample. No example
has been compiled at this checkpoint.

## Integration and provenance

- Shared carriers: [FinDist.Basic](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/Basic.lean).
- Shared converse: [ObservableMixture, support characterization](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/ObservableMixture.lean#L94-L145).
- Coordinate with #323, #391/#395, #450, #397 and #464/#472/#473.
  Do not replace their carriers or claim their implementation.
- Source: Robert Kirkby, LeanEconomics/DynamicProgramming,
  Apache-2.0, revision 0d9ef27d23dede6661b9ffeb71d653cf37a426cc.
  [Forward](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/Extensions/ValueOfInformation/ValueOfInformation/Blackwell.lean#L62-L90)
  (payoff_garble, value_garble_le);
  [bounds](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/Extensions/ValueOfInformation/ValueOfInformation/Blackwell.lean#L148-L174)
  (value_noInfo_le, value_le_perfect);
  [converse](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/Extensions/ValueOfInformation/ValueOfInformation/Converse.lean#L74-L151)
  (blackwell_converse, blackwell);
  [binary](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/Extensions/ValueOfInformation/ValueOfInformation/BinarySignals.lean#L35-L82)
  (binExp_garble, value_guess, value_strict).
- David Blackwell (1953), *Equivalent Comparisons of Experiments*,
  Annals of Mathematical Statistics 24(2), 265–272.
  [DOI](https://doi.org/10.1214/aoms/1177729032).
- Preserve source author credit and attribution per
  [Robert's permission](https://github.com/matheconlib/matheconlib/issues/474#issuecomment-7469068790)
  and [Bo's integration guidance](https://github.com/matheconlib/matheconlib/issues/447#issuecomment-7464952146).
  Source headers and theorem text were inspected; dependency closure and
  destination compatibility remain unaudited.

## Implementation gates

1. Obtain agreement on the finite forward contract and placement in #476.
2. Implement the forward theorem and value characterization on a current
   upstream baseline; no new shared carrier.
3. Regenerate imports, compile examples, run lake build and
   scripts/check-proof-integrity.py; compare warnings and verify public imports.
4. Review statement fidelity independently; record exact source and destination
   revisions and actual CI evidence.
5. Agree the converse scope and compare the two proof routes; then implement
   weighted equivalence and full-support corollary in a separate focused PR.
