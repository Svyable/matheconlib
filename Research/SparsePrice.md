# Sparse optimal posted prices

The model is the public-price subfamily of #118 with values fixed before the seed. Each price lies in 1 through k. Distinct prices with positive probability are counted, regardless of the number of seeds used to implement them. No support claim is made for arbitrary balanced mechanisms.

The cumulative function F is k times the probability of a price at most its argument. Its difference at i divided by k is the mass on i. Monotonicity and the endpoints are exactly what is needed to recover those masses. Each positive difference creates one new level and zero contributes the initial level.

For seller 0 and buyer b, missed mass times k is k − F(b). For seller a+1 and buyer k+1, it is F(a). For seller a+1 and buyer b in the interior, it is k − F(b) + F(a). Multiplication by surplus gives the three fields of Optimal. The whole range always trades. Nonpositive surpluses have zero loss. At either middle split d, the two boundary inequalities imply k times the loss cap is at least d(k−d), so the benchmark cannot be improved.

## Square-root support

The lower bound forces a new CDF level at each of floor(sqrt(k)/4) consecutive central splits. For the upper bound the left CDF takes the earliest index with the same integer reciprocal code, and the other side is reflected. Equal codes imply the squared distance from the middle pays for the rounding error. This gives at most 128(floor(sqrt(k))+1)+1 prices, without optimizing constants.

## Exact 99-tick result

The 19 price locations are 25, 34, 40, 43, 45 through 55, 57, 61, 68 and 79. The independent verifier gives their exact probabilities by consecutive differences. The lower certificate uses 20 strictly increasing cumulative levels, including zero and the final endpoint. Both endpoints matter. The Lean witness is checked by kernel reduction and the real lower bound is independent of its rational denominator.

Run `python3 Research/verify99.py` and `lake env lean MathEconLibTest/Mechanism/BilateralTrade/SparsePrice.lean`. The Python test is redundant. No priority claim. The related repeated learning problem (Cesa-Bianchi et al., JMLR 2024, https://www.jmlr.org/papers/v25/23-1627.html) measures regret over rounds, a different objective.
