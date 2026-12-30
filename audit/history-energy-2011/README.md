# Held native energy identity companion to Arthur's #2011

Pinned exact source: Arthur Freitas Ramos, `132f7676f1737abbb56e137ce2b26e089dbce647`.
The History kernel/law, prefix recursion, and centered moment theorem are the author's original APIs. This companion was independently prepared with AI assistance. No author commits modified, no upstream PR, no workflow or CI; proof candidates pending compilation.

For finite draw alphabet and a real inner-product space, conditional centering is required at each prefix (including null prefixes, as in the donor theorem). The energy at horizon T equals the sum over t<T of expected conditional squared increments, and equals the expectation of a pathwise predictable variance sum. A pathwise budget on positive-mass terminal histories suffices to bound energy. No independent draws or fixed opponent are needed. No new constants or infinite-horizon claim.

An exact attaining family: one centered step equal to +b or -b, each with probability p/2, or 0 with probability 1-p (0≤p≤1, b>0); all later steps zero. The predictable variance and terminal energy both equal p b², and additional deterministic zero rounds add no cost. This is a written finite witness. Root review #2011 independently tested 2,187 depth-three adaptive binary probability kernels and 13,122 threshold events; no claim those tests compile Lean.

Replay once a narrow CI slot is approved: `lake build +MathEconLib.Probability.FinDist.HistoryEnergy`; `lake env lean -DwarningAsError=true MathEconLib/Probability/FinDist/HistoryEnergy.lean`; inspect five named standard-only axiom reports; `lake env leanchecker --fresh MathEconLib.Probability.FinDist.HistoryEnergy`.
