# ID93 — side prices for submodular allocation

Base 6bca3e19a81f1622a5ed7b868824c1e825463816. Exact donor sources: Edmonds #1606 pin81d0ba606a8eb6dc0f27e5e61bd74259f04ff15e blob2e2953fe6; FiniteLP #1361 pincc63a08afeee1a651b3767ba38ff1691dbdc8803 bloba66d1623; Toda Farkas same staged exact blob973560bb. All Apache-2.0 headers preserved; no code rewrite. The held dependencies remain unmerged upstream. No overlap with native ordinary signed support or marginal price optimality.

For a normalized monotone submodular base and any additional linear capacity rows, if a nonnegative feasible allocation exists, the optimal value is the minimum over nonnegative side prices of native signed greedy support at adjusted returns plus capacity bill. The proof consumes exact mixed LP duality and compresses the coalition prices through native greedy support. Not an algorithmic complexity guarantee or novel mathematical priority claim. Exact two-user rank-one example: basic greedy violates half-unit cap, optimum two with side price two and adjusted equal rewards.

Verification pending.
