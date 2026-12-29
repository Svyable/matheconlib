# When a shared threshold costs welfare

## Archival starting point

Yu. I. Zhuravlev and A. F. Mukhamedgaliev, [Russian original](https://www.mathnet.ru/rus/zvmmf6057), 1976, pp. 1551–1558, [translation](https://doi.org/10.1016/0041-5553(76)90051-3), pp. 166–173. The article gives Moscow and an editorial receipt of 25 June 1975. The city alone does not establish an institutional affiliation.

On a labelled table they vary both a formalization map and a predictor to improve correct classifications. In modern shorthand the objective is $\max_{\alpha,\beta}\sum_i 1\{B_\beta(A_\alpha(V))_i=y_i\}$. The table-level notation allows training observations to matter. This is sample performance. Labels used for tuning cannot serve as independent validation.

On p. 1554 one qualitative rule reports a fixed category $u$ if all rival area gaps clear a cutoff and a ratio clears another. Otherwise that feature is unknown. For positive denominator this becomes an upper orthant with two coordinates
$$x_i=(\min_{q\ne u}(S_{iu}-S_{iq}),S_{iu}/D_i),\qquad D_i=\sum_{j=1}^{k-1}S_{ij}.$$
The printed lower index is 1 despite category 0. Assume at least one rival. The later fallback classification on p. 1556 is a separate decision. A class must beat the combined rival score strictly. The last two pages rank influences in layers and vary a chosen parameter as long as quality improves. I found no global guarantee for this procedure.

## Modern theorem

Take a finite nonempty set of states with a MEL FinDist law $\mu$, real scores in $d$ coordinates and arbitrary real thresholds. Give relief iff $q_t(i)=[\forall j,\ t_j\le x_{ij}]$. Let $g_i$ be the incremental utility of relief. Full information chooses $p_i=[g_i>0]$ with a harmless convention at ties. Each mistake costs $c_i=\mu_i|g_i|$.

Make a hyperedge for each negative $i$ and each choice of one positive $w(j)$ per coordinate satisfying $x_{w(j),j}\le x_{ij}$. The edge consists of $i$ and all chosen rows. Repetition is allowed. Write $\tau_c$ for the least total vertex weight meeting every edge.

$$\max_t\sum_i\mu_i g_iq_t(i)=\sum_i\mu_i\max(g_i,0)-\tau_c.$$

**Proof.** A correctly rejected negative fails a coordinate. Its positive witness in that coordinate cannot pass, so the error set meets the edge. Conversely delete a hitting set. In each coordinate set the threshold to the minimum retained positive value. If no positive remains, use the column maximum plus one. A retained negative passing all thresholds would supply a disjoint edge via the minimizing rows. With zero coordinates a negative alone forms an edge and every gate passes. Thus all retained rows are correct. Nonnegative prices imply that the cost of actual mistakes is at most the deletion cost. The two inequalities match. There are finitely many masks, each with a representative in the observed grid including the additional upper level. Finally subtract realized utility statewise from the full-information benchmark and use linearity of expectation.

**Sharp witness size.** For $d\ge1$ use $d$ positives, each all ones except for a private zero in its own coordinate. One all-zero negative needs every positive to force acceptance. Each proper subtable is feasible, so $d+1$ is sharp. In dimension two the positives $(0,1),(1,0)$ and negative $(0,0)$ are the smallest counterexample to sufficiency of pairwise checks. No two-row table can fail if all its pairs are feasible and a coordinate exists. In one dimension every conflict has size at most two. The size argument is on paper with executable checks.

**A synthetic relief decision.** Four equally likely states have rows $(0,2),(2,0),(1,1),(0,1)$ and gains $5,4,-3,-3$. The edges are $\{1,2,3\}$ and $\{1,2,4\}$. Paying for each negative separately costs 6 before normalization. Forgoing relief in state 2 costs 4 and hits both edges. Threshold $(0,2)$ attains $5/4$ versus $9/4$ at full information. Summing independent per-edge lower bounds double counts shared rows.

**Orientation matters.** With two freely assigned actions take the smaller transversal price for the target and its complement, keeping absolute costs. This follows by interchanging the actions and observing that constants are available when $d>0$. With more actions, enumerate ordered pairs and add the difference between the unrestricted benchmark and the pair benchmark. This is a mathematical corollary, separate from the fixed-orientation Lean proof. No threshold cost, inter-state budget or dynamic feasibility constraint is implicit.

## Prior art and scope

The [maximum weight feasible subsystem literature](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/RyanJennifer1.pdf) already uses covering of inconsistent subsystems. [Monotone conjunction learning](https://www.cs.cmu.edu/~ninamf/ML10/lect0329.pdf) already has hard disagreement instances. The specific point here is an explicit witness system, recovery of a threshold from any cover, and the native utility identity. There is no claim of priority or efficient optimization in variable dimension.

## Bibliographical checks

* Reference 2 in the 1976 paper names features and gives 170–183. [Zhuravlev and Sh. E. Tulyaganov's 1972 record](https://www.mathnet.ru/eng/zvmmf6710) concerns objects and gives 170–184. [Gulyamov and Zhuravlev](https://www.mathnet.ru/eng/zvmmf6609) study training-table experts. [Kul'yanov 1974](https://www.mathnet.ru/eng/zvmmf6360) gives a related optimization involving refusals. These links do not attribute our loss formula to any of them.
* The [1979 control-sample paper](https://www.mathnet.ru/eng/zvmmf5406) treats algebraic synthesis for a specified sample. [Dokukin 2006](https://www.mathnet.ru/eng/zvmmf492) is a related optimization source. Neither record alone establishes generalization. The 1976 forward bibliographical traces [here](https://www.mathnet.ru/eng/zvmmf634) and [here](https://www.mathnet.ru/eng/da59) do not establish reuse of the theorem.
* [Ivakhnenko 1971](https://gmdh.net/articles/history/polynomial.pdf) generates polynomial candidates and compares them using external data. [S. M. Yefimenko 2014](https://astrid.irtc.org.ua/attach/IMCS/2014_6/11.pdf), International Research and Training Center for Information Technologies and Systems, considers combinatorial search with recurrent parallel computations. The [Ukrainian dissertation record](https://www.uacademic.info/ua/document/0525U000523) points to Stepashko, Yefimenko and Savchenko's 2014 Kyiv monograph. The search spaces differ. Exhaustive enumeration in one does not certify a pruning heuristic in the other.
* [Kantorovich's 1939 production study](https://resistir.info/livros/kantorovich_mathematical_methods.pdf), Leningrad State University, is read via a later English translation. Resource prices bound feasible production. A transversal price here is a discrete minimum and need not equal a fractional price certificate.

## Integration

The [MEL comparison tree](https://github.com/matheconlib/matheconlib/tree/2c0d693ea541630ad2179f0624014a202db31c18/MathEconLib) separates preference representation in Decision/ExpectedUtility from computation in Probability/FinDist/Expect. We use expect_mono and expect_sub. Statistics/LinearRegression controls fitted values, which can supply scores. DynamicProgramming/Bellman can supply differences of continuation values only if action feasibility separates by state. Welfare/Transport addresses transferring preferences. [Blackwell #676](https://github.com/matheconlib/matheconlib/pull/676) concerns garbling, whereas the available deterministic threshold maps must obey geometry. [Merger signals #1944](https://github.com/matheconlib/matheconlib/pull/1944) suggests comparing two reserve actions. Neither proposal is imported. Mathlib finite maxima and order comparisons enter through SharedGate. No exhaustive absence claim is made. No LibLib adoption is inferred.
