# Payoff-sensitive value of information for a two-action menu

Fork-only review draft. This is not the dimension-sharp posterior-recovery
bound already in fork #75 or a substitute for the binary-state replay API
in upstream #739. It holds for arbitrarily many states but two actions,
and can give a much smaller value-loss guarantee when the active decision
depends on only a few coordinates.

## Result

Fix one coarse-signal cell. Let p_j be the fine posterior with conditional
weight w_j and let q be their mean. For two payoff rows u and v, put
d = v − u and Δ = Σ_j w_j ||p_j − q||₂² (conditional Brier reward loss).
The gain from observing the fine signal is

    G = Σ_j w_j max(p_j · u, p_j · v) − max(q · u, q · v).

For any real constant c,

    4 G² ≤ Δ Σ_i (d_i − c)².

Taking c to be the mean coordinate of d optimizes this bound. Unlike a
generic dimension-dependent guarantee, adding any number of payoff-neutral
states does not change the coefficient when the payoff contrast is
centered at zero and only the original states carry a contrast.

Proof: expand the maximum as one baseline payoff and one positive-part
term. The baseline cancels. The gain in the positive part is at most the
positive part of the posterior increment's payoff contrast. Its mean is
zero, hence its expected positive part is half its expected absolute value.
Cauchy–Schwarz twice, exploiting each posterior increment's zero sum to
center d, gives the squared claim.

## Sharp control

Three states with coarse posterior (1/4, 1/4, 1/2) and equally likely
fine posteriors (1/2, 0, 1/2) and (0, 1/2, 1/2). Let actions reward
guessing the first or second state, both giving zero in the third state.
Then G=1/4, Δ=1/8 and Σ_i d_i²=2, exactly attaining equality. The third
state carries half the prior and is not a zero-mass padding trick.
The unrestricted 3-state posterior-replay estimate gives √(1/12),
strictly above 1/4.

The standalone Lean statements formalize the weighted finite posterior
model and the exact control. No new probability carrier is introduced.
Reusing the FinDist conditional-expectation and scoring APIs is a later
integration step; this change touches no upstream APIs. No priority
claim for the underlying convexity and Cauchy–Schwarz argument.
