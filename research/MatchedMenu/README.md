# Strict-majority menus

Yu. I. Zhuravlev and A. F. Mukhamedgaliev, [ZhVMiMF 16 (1976), 1551–1558](https://www.mathnet.ru/eng/zvmmf6057), §3, use row importance times feature weight in a proximity score. A class must strictly beat the sum of all other classes. Their optimization discussion motivates the following modern problem.

Take one exemplar per class. Each observed column matches one common feature in every class. Allow a sum of r nonnegative row–feature products, including zero activations. Each component is a nonnegative class vector scaled by a nonnegative number specific to the column.

The exact_menu theorem characterizes the induced policies. They are precisely the functions into actions or fallback that use at most r distinct actions. If a mixture wins on an action, some component already strictly wins on it, by linearity of that margin. No component can win twice on different actions. Conversely use one unit vector per menu entry and activate the entries named by the policy. Zero activation gives fallback. Entries may repeat.

MatchedWelfare uses FinDist to prove attainment with arbitrary state utilities, pooled observations and a state-dependent outside option. For perfectly informative signals, paying a nonnegative gain only for a correct rescue, dominate and hits reduce the optimum to the largest total prior-weighted gain of a menu. For k equally likely labels with unit gains the exact fraction is min(r,k)/k by count_bound and count_attained for r ≤ k, and by including all actions for r ≥ k. Two columns already distinguish one component from two.

This restriction matters. With class-dependent matches one component may win many different classes. Plurality also invalidates the proof. The claim concerns strict majority with freely selectable common columns. It makes no historical or mathematical priority claim and no prediction guarantee outside the specified table.

From the repository root run `bash research/MatchedMenu/verify.sh`. The checker replays the new modules against their imports. The axiom audit lists the named results.

## Exchange test

A. Yu. Smetanin [2008, p. 535 and reference 3](https://www.mathnet.ru/eng/zvmmf173) cites Isaev and Zhuravlev [1979](https://www.mathnet.ru/eng/zvmmf5406) and discusses a conditional matroid argument. Here the ground elements are controls. By fits_iff, one component fits a collection precisely when it uses at most one class. The blocked theorem gives an augmentation failure whenever a singleton requests a different class from a feasible set of at least two controls. This is a test in our model. It makes no claim that Smetanin's hypotheses hold for it. The script also requests full fresh replay of the welfare module and its transitive imports.

## Sharp guarantee beyond common matches

MatchedRounding allows different feature matches in every class. For one coefficient vector per class, any independent nonnegative table can be rounded to r nonnegative products retaining at least r/k of its correctly classified reward, for 0 ≤ r ≤ k. Class response functions may even be nonlinear. Each must depend only on its own class vector, vanish at zero and be nonnegative on the comparator. The weights on correct decisions must be nonnegative.

Keep r classes and zero all others. Every previously correct control whose class is kept remains correct. The resulting table factors by using one component for each retained class. Translate the selected classes cyclically through the k positions. Each label survives r times. One shift therefore retains the claimed fraction. The diagonal theorem bounds hits by r for the common-feature instance with k distinct controls. The identity table wins all k independently and the menu construction attains r. Separate training exemplars with independently adjustable coefficients inside a class require a different argument.

The final fresh check targets MatchedRounding, including its imports.
