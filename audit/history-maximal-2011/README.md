# Held finite first-crossing maximal inequality

Parent: held native HistoryEnergy companion, preserving Arthur #2011 at `132f7676f1737abbb56e137ce2b26e089dbce647`.

Use the dependent History prefix recursion to record whether the norm has ever been at least b. Stop before the next draw if the prefix has already crossed. The stopped increments remain conditionally centered, with zero second moment after stopping. A witness invariant proves equality to the original process before crossing, and norm at least b after crossing. The exact energy identity then bounds stopped energy by original energy, and the ordinary finite expectation comparison gives

`Pr(crossed by T) * b² ≤ E ‖M_T‖²`, hence `Pr(crossed by T) ≤ E ‖M_T‖² / b²` for b>0.

This is the classical finite maximal inequality, not a novelty claim. It applies to arbitrary prefix-dependent kernels and not just independent draws. The one-step mixed ±b/0 control in the energy parent's README attains equality for any p in [0,1]. Deterministic increments afterwards preserve equality. No infinite horizon or continuous-time claim. All definitions/proofs are uncompiled candidate source; no hosted CI pending; no author branch modifications or upstream PR. 

Replay once a slot is approved: `lake build +MathEconLib.Probability.FinDist.HistoryMaximal`; `lake env lean -DwarningAsError=true MathEconLib/Probability/FinDist/HistoryMaximal.lean`; inspect six named axiom audits plus the five energy audits and `lake env leanchecker --fresh MathEconLib.Probability.FinDist.HistoryMaximal`.
