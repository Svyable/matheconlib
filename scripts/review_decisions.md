# Decision experiment self-review

This is a fork-only review aid. Run it against the candidate checkout after building its imports. Keep the controls separate from the economic PR diff. The runner changes temporary copies only.

```sh
git show origin/review/decision-mutations:scripts/review_decisions.py > /tmp/review_decisions.py
# For the advice experiment
lake env python3 /tmp/review_decisions.py NoisyAdvice AdviceExperiment
# For the paid review experiment
lake env python3 /tmp/review_decisions.py PaidReview ReviewExperiment
```

For an algebra-only checkout, pass just NoisyAdvice or PaidReview. Named modules are required. The runner checks every supported module present. The two bridge branches are independent. A combined checkout runs eleven controls.

## Review checklist

1. Verify the PR head and base. Rebuild the modules, inspect the actual theorem statements, print axioms and replay each module with leanchecker.
2. Run the positive examples against the definitions without their main proof. Replace one definition at a time. Require an example reducing to False. Compilation failures, ambiguous replacements and surviving changes require investigation.
3. Check both sides of an asymmetric error channel. With rates zero and one, all messages are true. That case alone misses preference reversal. The noiseless test separates it.
4. Check report weighting independently. For two equally likely states and matching payoffs 6 and 4, the perfect signal is worth 5 and blind choice 3. An independent fair report carries recoverable loss 1 per output in joint weights. Reviewing only on true at a fee of 1 gives 7/2. A null report has loss zero.
5. Confirm the full workflow conclusion for the same SHA and review upstream comments before promoting.

## Initial review

| Fork PR | Commit | Mutations in its checkout |
| --- | --- | --- |
| #170 | 319f383e0fc9c84dfd6298d68b27eb8303979dd0 | 1 |
| #171 | 8cb72499695dff4295c9b1decfb996e778797088 | 2 |
| #172 | 9dc48147f9676c1972344258d403a514a0bb0e4d | 4 including #170 |
| #173 | bae1eada2fe1994a1c37135b581b58cd8f0d3b8a | 7 including #171 |

All eleven distinct controls were rejected in a combined local run with Lean 4.35.0-rc2. The pinned project build runs separately in GitHub Actions. The script is a manual self-review step, independent of CI. It uses the [negative control approach](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/tools) with original economic examples.
