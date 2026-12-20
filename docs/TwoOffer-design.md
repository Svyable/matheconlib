## Proposal overview

How much is one historical observation worth to a firm hiring one of two applicants? Add a finite worked example alongside the [job search design](https://github.com/matheconlib/matheconlib/issues/474).

## Mathematical and economic specification

The firm observes the first productivity X and an independent historical draw Z from the same finite population. It hires immediately if X exceeds Z, waits for the second applicant Y if X is lower, and flips a fair coin on ties. Y is independent of both draws. Hiring is compulsory and the order is fixed.

Relative to choosing an applicant by a blind fair coin, the expected gain is E|X−Z|/4, even for signed productivities. For nonnegative productivities the rule earns at least half of E max(X,Y). The half guarantee alone also follows from a blind coin. The premium quantifies the gain from data.

## Foundations

Use nested FinDist expectations to encode independence. Exchanging the first draw and its sample makes the two payoffs sum to max(X,Z) + Y. The coin is averaged analytically.

## Proposed Lean interface

TwoOffer.payoff, sample_premium and prophet_le_twice_payoff. The rule uses no sample from the second population. A worked example could keep the supporting lemmas local.

## Examples and applications

For X uniform on {0,4} and Y fixed at 2 the blind coin earns 2, the sample rule earns 2.5 and perfect information earns 3. Sure offers 0 then 1 attain the factor two.

## Prior work and citations

[Rubinstein, Wang and Weinberg](https://arxiv.org/abs/1911.07945) give the general single-choice half guarantee using a sample from each distribution. [OpenAI family 111](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/111.md) studies general matroids and adversarial order. This fixed-order proof was written independently.

## Novelty claims

No priority claim.

## JEL codes

D81, D83

## Implementation

The fork contains the finite proofs and tie tests. Feedback welcome on whether to keep this entirely in the examples collection.
