# MathEconLib revolution: macro × welfare × dynamics

Bo's steer is the spine: macroeconomics and welfare, not a catalogue.
The library becomes one stack where each layer pays the next.

## Code stack

- math.OC × math.DS: Bellman operators, contraction, value iteration,
  policy improvement. Dynamics certifies, optimization chooses.
- math.PR × math.CO: stochastic order, monotone transitions, employment
  and earnings distributions. Probability moves, order compares.
- math.CA × math.OC: Solow steady states, general Golden Rule,
  dynamic inefficiency. Analysis characterizes, welfare judges.
- math.LO × math.CO: Pareto efficiency, weighted welfare, proper scoring.
  Logic licenses, combinatorics counts finite outcomes.
- math.FA × math.MP: general equilibrium and welfare theorems as the
  fixed-point roof over the finite computable base.

## Architecture rule

Finite exact core first, measurable/continuum bridge second, named
economic theorem third. Every module ships: definition, monotonicity,
contraction or order preservation, comparative static, worked example,
axiom-clean Lean proof. No theorem is a catalogue entry; each is a
caller for the layer below and an input to the layer above.

## Queue

1. Bellman operator library + caller (494/488 follow-up).
2. Employment/earnings stochastic order (482 follow-up).
3. General Golden Rule + dynamic inefficiency (453/563 follow-up).
4. Weighted welfare => Pareto + proper scoring bridge (441/397).
5. Merge green into fork, then upstream in small Bo-shaped PRs only
   with Sven approval per PR.

## Labels

Fork revolution work is internal until upstream review. Classical
theorems are formalization, not new economics. Exact Lean statements,
zero sorry, standard axioms, CI green at exact head or it does not ship.
