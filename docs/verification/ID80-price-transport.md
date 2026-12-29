# ID80 — price-index composition transport

Research slice, no worldwide priority claim. MEL base: 6bca3e19a81f1622a5ed7b868824c1e825463816. Brian Quistorff's Apache-2.0 source `MathEconLib/IndexNumber/Bilateral.lean` from [PR #619](https://github.com/matheconlib/matheconlib/pull/619) exact 93a87b7349b5acbe2adefb4465e04edee37cc407 preserved byte-for-byte. This proof consumes its Laspeyres and Paasche components, and the native FinDist expectation and map interfaces from base. PR #1472 supplies optional line coupling, but the result holds for any supplied coupling; no new transport optimizer is defined.

Prices strictly positive in base period, quantities nonnegative, positive base expenditures. The price index difference is at most the expected relative-price variation under a coupling of base-price expenditure shares; Lipschitz specialization. Sharp synthetic two-good case, and quantity-weighting falsifier. The result does not claim a Fisher index identity, empirical inflation accuracy, or any transport minimizer.

Focused verification pending; no upstream publication or merge.
