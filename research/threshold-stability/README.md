# Threshold-monotone choice and weighted contract stability

Research draft extending the existing contract-count slack work. No upstream or priority claim.

For each common nonnegative contract weight w and threshold λ, require that expanding a menu never reduces the number of chosen contracts with w≥λ. This is stronger than ordinary law of aggregate demand. Under substitutes and this threshold law, let X and Y be individually rational, and let U be the contracts in Y\X that both endpoints accept when offered singly against X. Then

    w(Y) + w(X ∩ Y) ≤ 2 w(X) + w(U).

At each threshold, assign every new contract outside U to an endpoint that rejects it. For one agent, let R be the assigned rejections. By substitutes every contract in R remains rejected in X∪R. Every contract in (X∩Y)∪R is chosen when that set is the menu, since it is a subset of individually rational Y and substitutes apply. Threshold monotonicity therefore charges the high-threshold R plus the high-threshold overlap to high-threshold X. Summing charges counts rejected new contracts once and overlapping incumbents twice. Summing threshold inequalities against consecutive nonnegative weight differences gives the displayed bound. Stable X has U empty. Setting all weights to one includes the sharp half-size example. Ordinary aggregate demand alone permits unbounded weight ratios, even with unit quotas: both endpoints of the single incumbent rank it above their alternative, while the two disjoint alternatives each have arbitrarily larger reported weight.

Lean certifies the local filtered-charge and finite aggregation steps. The native Market adapter, layer-cake sum and sharp weighted examples are not yet Lean endpoints. No changes to the public MathEconLib API. For the classical one-to-one source, see [Gutin–Neary–Yeo](https://arxiv.org/abs/2505.24637). Do not assert priority before comparing against weighted matching and matroid choice.

Replay: `lake env lean -DwarningAsError=true research/threshold-stability/ThresholdStability.lean`.
