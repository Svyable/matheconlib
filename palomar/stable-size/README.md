# Stable outcome size bound in matching with contracts

A Lean 4 formalization, packaged in the Palomar registry layout
(`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`).

## Statement

Take a many-to-many matching market with contracts in which every buyer's and
every seller's choice function satisfies **substitutes** and the **law of
aggregate demand**. Let `A` be a finite set of contracts that no single
contract blocks (for example, any stable outcome), and let `Y` be any finite
individually rational set of contracts. Then

    |Y| + |A ∩ Y| ≤ 2 |A|.

Consequences:

- every individually rational outcome is at most twice as large as every stable outcome;
- `|Y \ A| ≤ 2 |A \ Y|`;
- individual rationality of `A` itself is not needed.

The bound is attained (a two-by-two marriage market), and it fails without
either hypothesis: with substitutes but not the law of aggregate demand, or
with the law of aggregate demand but not substitutes, the ratio `|Y| / |A|`
is unbounded. All seven statements are compared:

| Theorem | Content |
| --- | --- |
| `StableSize.size_bound_of_unblocked` | main bound for sets unblocked by single contracts |
| `StableSize.stable_size_bound` | main bound for stable outcomes |
| `StableSize.stable_ncard_le_two_mul` | `|Y| ≤ 2|A|` |
| `StableSize.stable_ncard_sdiff_le` | `|Y \ A| ≤ 2|A \ Y|` |
| `StableSize.size_bound_tight` | equality is attained |
| `StableSize.aggregateDemand_necessary` | unbounded without the law of aggregate demand |
| `StableSize.substitutes_necessary` | unbounded without substitutes |

## Building and checking

Lean `v4.36.0`, Mathlib `v4.36.0`.

    lake exe cache get   # optional
    lake build Challenge Solution
    lake comparator --paranoid

`Challenge.lean` imports Mathlib only. The solution uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Credits and prior work

- G. Z. Gutin, P. R. Neary and A. Yeo, *Note on the size of a stable matching*,
  https://arxiv.org/abs/2505.24637 (2025), prove the one-to-one case. This
  result extends theirs to matching with contracts.
- A factor-one-half comparison for matroidal choice is known (Fleiner's matroid
  kernels; Y. Yokoi, https://arxiv.org/abs/2107.03076, Proposition 22).
  Substitutes with the law of aggregate demand is a strictly larger class
  (Yokoi, *Matroidal choice functions*, Remark 7.9).
- The model follows J. W. Hatfield and S. D. Kominers,
  https://doi.org/10.1016/j.geb.2016.01.002 (2017), and Hatfield and Milgrom
  (2005). Definitions follow MathEconLib's contracts library by Scott Duke
  Kominers (https://github.com/matheconlib/matheconlib), whose fiber-sum lemma
  is adapted here.

We found no statement of this bound in the contracts literature, but no
historical priority is claimed beyond that search.

## License

Apache 2.0. Copyright 2026 Sven Hardy Benson.
