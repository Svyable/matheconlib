# Design discussion: finite search versus verified computation

Held fork proposal, in response to Arthur Ramos's review of upstream #1023 at
27015c7e. Not an upstream API change. The old approved stationary code at
926c78f, #578, and their branches are untouched.

## 1. End-of-Line totality

On a finite carrier V, write successor s, predecessor p, designated source z.
Require s(z) ≠ z, p(z) = z, and p(s(z)) = z. If there is no v ≠ z with
p(s(v)) ≠ v, p is a left inverse for s everywhere. Thus s is injective,
hence surjective by finiteness. Take s(v)=z: v=p(z)=z, contradicting s(z)≠z.
This yields a stronger conclusion than the disjunctive loose-end condition.
Each source premise is independently necessary for this guarantee: the Bool
cycle, the false source with constant successor and identity predecessor, and
the identity graph are executable regression fixtures in
MathEconLibTest/GameTheory/EffectiveBoundaryRegression.lean.

This is a totality lemma for finite functions. It is not a claim about
polynomial circuits. The Boolean-cube adapter should specialize V to Fin n →
Bool. Keep circuit syntax, input encoding and complexity bounds separate from
the finite-function theorem. A later executable finite search could enumerate
vertices and run the decidable endpoint checker. Its exponential cost is not
a PPAD-hardness theorem.

## 2. Effective equilibrium: witness, not marker

The old run field is a bare function from real-valued games to real-valued
profiles. A classical-choice implementation is admissible inside that
structure; tagging it effective proves nothing about its evaluation.
Likewise an arbitrary function encoding a reduction is not a computational
reduction. Do not add a second unlinked status flag.

Proposed staged interface:
- Encoded finite input: finite player/action tables with rational payoffs
  encoded as natural-number data; an explicit input validity predicate.
- Output: finite rational profiles for approximate equilibrium, a rational
  error budget ε > 0, and an executable checker for simplex feasibility and
  every pure unilateral deviation inequality. Mixed-deviation soundness
  follows by expectation linearity. Exact mixed equilibria need a separate
  representation (rational outputs need not suffice for multiplayer games).
- Execution: a concrete program or a Mathlib computability witness on the
  chosen encodings. Correctness links its actual output to the existing
  StrategicGame Nash/approximate-Nash predicate, not just a marker.
- Existence/totality: prove completeness of a finite rational-grid search
  with an explicit payoff/mesh modulus; no classical choice of arbitrary
  real profiles may supply the execution witness by itself.
- Complexity: only after fixing the bit encoding, ε representation and
  cost semantics, state a polynomial bound or computational reduction.
  A solver may be computable but exponential. Soundness is not completeness
  and neither alone establishes efficiency.

Minimal consumer: a rational matching-pennies game, checker accepts the half-
half profile and rejects a pure/pure profile for ε below its deviation gain.
Negative controls: arbitrary classical existence cannot fill the explicit
program witness by fiat; a deliberately bad profile fails the checker;
erase the source premise and the Bool fixtures reject totality.

## 3. Review and merge order

Restore #1023 independently after saving the extras. PerformanceDifference
is a follow-up on its approved scope. MinEntropy belongs to its own consumer-
backed PR, not the stationary branch. The proposed computational layer should
have a separate design discussion before any public imports are introduced.

References: Arthur Ramos, #1023 review (Dec 24); anthropics/crypto-notes note
000054 (CC0; a source of motivation, not a claim of proved hardness here);
Mathlib finite self-map injectivity/surjectivity and computability vocabulary.
