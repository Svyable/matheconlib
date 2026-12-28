# ID85 — UNVERIFIED held candidate

Native finite propensity assignment and observed arm contrasts; pooled bias equals the sum of two normalized propensity–potential-outcome covariances. Standardization over positive-mass propensity cells identifies the average potential effect under the modeled conditional assignment and overlap. Candidate exact pooling preservation iff bias terms cancel. Concrete two-cell Simpson reversal: individual effects +1, pooled contrast -4, with treated/control arm means 7/2 and 15/2; standardized fine contrast +1.

Status: NOT fully verified. Earlier source build passed core theorems including constant support propensity and standardized contrast (one deprecated simplifier warning). Earlier test build elaborated the concrete arm means and reversal but failed on final standardization regression finite-instance elaboration. Latest source removes warning and adds pooling-preservation iff; latest test uses exact theorem application. These changes have not compiled, because the shared executor transport disconnected. No warning-fatal verification, named axiom audit or independent replay is claimed for this head. Resume with the existing shared pinned cache, no new download unless designated cache owner handles it.

Base native MEL main c4b8d5674cfe2186e4783210e0c020e6f38fd546, Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No dependencies changed. Scope search revealed no matching native Simpson/backdoor/ignorability/stratification PR; distinct from ID84 and ID88. No generic DAG claims, mathematical priority, or empirical identification beyond conditional assignment and overlap assumptions.

Held source checkpoint only, not ready for submission or counting.
