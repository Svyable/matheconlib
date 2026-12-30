# Held arbitrary-pivot bound for Wang's #1974

Exact author donor `2528cc8ec0f13c707c396a224bf660a03bc1acd5`. Optional independent client; no requested change, no upstream PR, no author branch change. Wang implemented the original two-ended bound and the cardinality count in his test; this file reuses that construction with a mixed injection.

For a strict sequence of stable outcomes indexed by 0..k with finite observed contract union U, choose any b. At every step strictly before b, pick a contract present before the step and permanently absent after it; at every later step, pick one entering the chain for the first time. Each chosen contract belongs to U but not A_b. Within each type they are distinct by permanence or first occurrence. Across types, equality would force presence at A_b by the endpoint intersection lemma, contradicting absence. Thus k + |A_b| ≤ |U| for every pivot b. Choosing the largest outcome improves the endpoint bound when it occurs in the interior. No LAD or finite ambient carrier.

Strictness in the abstract interval-occurrence model: [{5},{3,4},{2},{1}], U of size 5, k=3. Both endpoints have size 1, middle has size 2, so the interior bound is sharp and strictly better. These abstract contract sets are not asserted to arise in an actual stable market. Independent exact enumeration of 161,051 interval assignments, 1,680 qualifying antichains, 6,720 pivot checks, 4,800 sharp checks, 240 strict interior improvements. Written proof and finite controls only; Lean candidate not compiled because hosted CI held.

Replay when approved: `lake build MathEconLibTest.AuditPivot1974`, `lake env lean -DwarningAsError=true MathEconLibTest/AuditPivot1974.lean`, `lake env leanchecker --fresh MathEconLibTest.AuditPivot1974`; inspect named axiom output. `python3 audit/contract-pivot-1974/controls.py`.

No change requested to #1974's current scope or merge gate.
