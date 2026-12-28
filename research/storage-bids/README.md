# Comparing storage bids after a price cut

An isolated client of EnergyLib ced1d0ff724a568efef8c146be5d70d59104a608
and MathEconLib 1ee874551d0cc1ef62903a16630e4cd9d5ee5296. It does not add
a library dependency or enter the default build. Prepared with OpenAI Codex.

Bo Cowgill suggested comparing full optimizer sets in
[the chain expansion discussion](https://github.com/matheconlib/matheconlib/issues/1181).
This is a separate scalar energy example. It does not settle the chain application.
The proof uses the native StrongSetLE from ForMathlib.Order.StrongSetOrder.
For a strict price cut, two optimality inequalities give a stronger result than
ordering the two sets. Every old quantity is at most every new quantity,
even for a finite nonconvex menu or a nonlinear fixed revenue function.
Equal prices can reverse arbitrary tie selections, but meet and join still work.
The menu and revenue must stay fixed. The comparison alone gives no existence.
EnergyLib.Storage.Bids.best supplies attainment for a nonnegative interval cap.


## What can explain a reversal?

With a fixed feasible menu and fixed revenue, if a price falls by $2/MWh and
purchases fall by 10 MWh, the two decisions together forgo at least $20.
For the menu {0,10} with revenue $3/MWh, buying 10 at $4 and zero at $2
loses $10 each time. This attains the bound. It cannot identify which decision
was worse. A changed cap or changed revenue invalidates this interpretation.

## Reproduce

Run bash research/storage-bids/check.sh from this repository with ENERGY
set to the absolute checkout of the EnergyLib commit above. Requires the
pinned Lake dependencies. Replay.lean is an external IO driver using Lean's
kernel replay on the ten roots and their dependencies in an empty environment.
No theorem imports the driver. Mutants.lean tests equal prices and a shrinking cap.
