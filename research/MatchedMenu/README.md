# Strict-majority menus

Yu. I. Zhuravlev and A. F. Mukhamedgaliev, [ZhVMiMF 16 (1976), 1551–1558](https://www.mathnet.ru/eng/zvmmf6057), §3, use row importance times feature weight in a proximity score. A class must strictly beat the sum of all other classes. Their optimization discussion motivates the following modern problem.

Take one exemplar per class. Each observed column matches one common feature in every class. Allow a sum of r nonnegative row–feature products, including zero activations. Each component is a nonnegative class vector scaled by a nonnegative number specific to the column.

The exact_menu theorem characterizes the induced policies. They are precisely the functions into actions or fallback that use at most r distinct actions. If a mixture wins on an action, some component already strictly wins on it, by linearity of that margin. No component can win twice on different actions. Conversely use one unit vector per menu entry and activate the entries named by the policy. Zero activation gives fallback. Entries may repeat.

MatchedWelfare uses FinDist to prove attainment with arbitrary state utilities, pooled observations and a state-dependent outside option. For perfectly informative signals, paying a nonnegative gain only for a correct rescue, dominate and hits reduce the optimum to the largest total prior-weighted gain of a menu. For k equally likely labels with unit gains the exact fraction is min(r,k)/k by count_bound and count_attained for r ≤ k, and by including all actions for r ≥ k. Two columns already distinguish one component from two.

This restriction matters. With class-dependent matches one component may win many different classes. Plurality also invalidates the proof. The claim concerns strict majority with freely selectable common columns. It makes no historical or mathematical priority claim and no prediction guarantee outside the specified table.

From the repository root run `bash research/MatchedMenu/verify.sh`. The checker replays the new modules against their imports. The axiom audit lists the named results.
