"""Independent finite controls for the two-deletion design theorem.

The order of labels is immaterial. Enumerate all sorted samples from the grid
0, ..., q and compute the smallest range after dropping up to 2*k points.
For n <= 7 also check all subsets of exactly n-2*k surviving indices. Every
such subset is attainable by two disjoint size-k deletion sets. A larger
surviving set cannot have a smaller range than all its size-(n-2*k) subsets.
"""
from itertools import combinations, combinations_with_replacement


def verify():
    cases = samples = checked_subsets = 0
    for n in range(2, 11):
        for k in range((n - 2) // 2 + 1):
            m = n - 2 * k - 1
            q = (n - 1) // m
            stair = tuple(i // m for i in range(n))
            if min(stair[i + m] - stair[i] for i in range(2 * k + 1)) != 1:
                raise ArithmeticError(("staircase", n, k, stair))
            if (q == 1) != (n >= 4 * k + 2):
                raise ArithmeticError(("threshold", n, k))
            subsets = tuple(combinations(range(n), m + 1)) if n <= 7 else ()
            best = 0
            for x in combinations_with_replacement(range(q + 1), n):
                spread = min(x[i + m] - x[i] for i in range(2 * k + 1))
                if subsets:
                    brute = min(x[s[-1]] - x[s[0]] for s in subsets)
                    if spread != brute:
                        raise ArithmeticError(("deletions", n, k, x, spread, brute))
                    checked_subsets += len(subsets)
                best = max(best, spread)
                samples += 1
            if best != 1:
                raise ArithmeticError(("optimality", n, k, best))
            cases += 1
    print(f"PASS {cases} parameter pairs, {samples} designs, {checked_subsets} retained subsets")


if __name__ == "__main__":
    verify()
