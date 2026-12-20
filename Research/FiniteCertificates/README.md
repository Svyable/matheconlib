# Three finite certificates

These are standalone Lean 4.36 experiments for the fork, with no change to
the public import surface. The tests use exact integers. No priority claim.

## Random prices on the bilateral trade grid

For k+2 ticks numbered 0 through k+1, k positive, consider lotteries over
integer prices drawn before reports. Trade at price p iff s ≤ p ≤ b.
Measure expected lost surplus relative to efficient trade, then take the
worst valuation pair. The exact minimax loss among rational lotteries is

    floor(k/2) ceil(k/2) / k.

Choose each interior price once. An interval with surplus d ≤ k captures
at least d tickets, so loss times k is at most d(k−d). A longer interval
captures every ticket. For the converse split at a=floor(k/2). The intervals
[0,a] and [a+1,k+1] partition every possible price. If the first gets mass
u, one of a(1−u) and (k−a)u must be at least a(k−a)/k.

Lottery.lean proves both inequalities after clearing denominators. A Law
uses cumulative counts strictly below each tick. Every rational lottery
has this representation. For k=8 the guarantee is 2 ticks, versus 4 in
the deterministic two-message [frontier](https://github.com/Svyable/matheconlib/pull/90).
This does not optimize over all randomized incentive-compatible mechanisms.

## Binary decisions

Binary.lean uses empirical report pairs with integer posterior numerators
on a common grid D and state rewards between 0 and K. An arbitrary menu
with an attained envelope V has squared positive total value loss bounded
by K² times sample size times total squared posterior displacement.
Each action has slope between −K and K. Taking a maximum preserves this
bound. Summing and using the elementary sum-of-squares inequality finishes.
The guessing example attains equality at every symmetric displacement.

For coherent pooling, after normalizing, mean squared displacement is
half the binary Brier reward loss in [#904](https://github.com/matheconlib/matheconlib/pull/904).
The file proves the envelope bound and sharp example. It does not build the
experiment-to-posterior map or import the Brier identity.

## Strategic deviations

Tree.lean fixes one opponent. Replies can use the entire sequence of past
states. A finite list of equiprobable successor draws with repetitions
encodes each rational transition row using a common denominator. A one-step
upper or lower Bellman inequality propagates to every finite horizon.
Terminal error E costs at most (p/q)^n E after n stages. The proof clears
denominators by multiplying each stage by q times the row length.
The upper and lower tests can be applied to the two opposing deviation
models independently. No infinite-horizon limit, equilibrium existence,
or bridge to MathEconLib's mixed profiles is asserted.
