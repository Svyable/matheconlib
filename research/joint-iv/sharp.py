"""Sharp binary-IV sensitivity intervals by exact primal/dual certificates.

The two observed laws are conditional on Z=0,1. Cell order is (D,Y) = 00,01,10,11.
The six digits of a latent type are D0,D1,Y00,Y01,Y10,Y11 with outcomes indexed by
(instrument, treatment). The same latent law applies to both instrument arms.
"""
from fractions import Fraction as Q
from itertools import product


TYPES = tuple(product((0, 1), repeat=6))


def complier(t):
    return int(t[:2] == (0, 1))


def defier(t):
    return int(t[:2] == (1, 0))


def direct(t):
    # Count the union once, even if both potential outcomes change.
    return int(t[2:4] != t[4:6])


def effect(t):
    return complier(t) * (t[3] - t[2])


def cell(t, z):
    return 2 * t[z] + t[2 + 2*z + t[z]]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def exact(x):
    if isinstance(x, float):
        raise ValueError("Use a fraction or decimal string, not a float")
    return Q(x)


def problem(arms, delta, epsilon):
    arms = tuple(tuple(map(exact, row)) for row in arms)
    delta, epsilon = exact(delta), exact(epsilon)
    if (len(arms) != 2 or any(len(r) != 4 or min(r) < 0 or sum(r) != 1 for r in arms)
            or not 0 <= delta <= 1 or not 0 <= epsilon <= 1):
        raise ValueError("Invalid arm probabilities or sensitivity caps")
    if sum(arms[1][2:]) <= sum(arms[0][2:]):
        raise ValueError("Orient the instrument for a strictly positive first stage")
    # Divide every population weight by complier mass. Each arm's fourth cell
    # follows by normalization. The last two columns are nonnegative slacks.
    A = [[Q(cell(t, z) == j) - arms[z][j] for t in TYPES] + [Q(0), Q(0)]
         for z in range(2) for j in range(3)]
    A += [[defier(t) - delta for t in TYPES] + [Q(1), Q(0)],
          [direct(t) - epsilon for t in TYPES] + [Q(0), Q(1)],
          [Q(complier(t)) for t in TYPES] + [Q(0), Q(0)]]
    return arms, delta, epsilon, A


def simplex(A, objective):
    """Maximize c*x under A*x = (0,...,0,1), x >= 0. Bland pivots, exact arithmetic."""
    m, n = len(A), len(objective)
    # Retain the artificial columns as the accumulated change of basis.
    rows = [r + [Q(i == j) for j in range(m)] + [Q(i == m-1)]
            for i, r in enumerate(A)]
    basis = list(range(n, n+m))

    def pivot(i, j):
        r = [v / rows[i][j] for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[j]:
                factor = row[j]
                rows[k] = [v - factor*w for v, w in zip(row, r)]
        rows[i], basis[i] = r, j

    def optimize(c):
        while True:
            prices = [c[j] for j in basis]
            entering = next((j for j, v in enumerate(c)
                             if v > dot(prices, (r[j] for r in rows))), None)
            if entering is None:
                return prices
            choices = ((r[-1]/r[entering], basis[i], i)
                       for i, r in enumerate(rows) if r[entering] > 0)
            leaving = min(choices, default=None)
            if leaving is None:
                raise ArithmeticError("Unbounded LP")
            pivot(leaving[2], entering)

    optimize([Q(0)]*n + [Q(-1)]*m)
    for i, j in enumerate(basis):
        if j >= n:
            if rows[i][-1]:
                raise ValueError("No population matches the data and both caps")
            k = next((k for k in range(n) if rows[i][k]), None)
            if k is None:
                raise ArithmeticError("Redundant equation in response-type design")
            pivot(i, k)
    prices = optimize(objective)
    x = [Q(0)]*n
    for j, r in zip(basis, rows):
        x[j] = r[-1]
    dual = [dot(prices, (r[n+j] for r in rows)) for j in range(m)]
    return x, dual


def verify(arms, delta, epsilon, side, result):
    """Check a purported witness and its global bound without running simplex."""
    arms, delta, epsilon, A = problem(arms, delta, epsilon)
    if side not in (-1, 1):
        raise ValueError("Side must be -1 or +1")
    population = result["population"]
    weights = [exact(population.get(''.join(map(str, t)), 0)) for t in TYPES]
    dual = list(map(exact, result["dual"]))
    value = exact(result["value"])
    if len(dual) != 9 or min(weights) < 0 or sum(weights) != 1:
        raise ValueError("Invalid certificate dimensions or masses")
    if set(population) - {''.join(map(str, t)) for t in TYPES}:
        raise ValueError("Malformed response type")
    for z, row in enumerate(arms):
        for j, p in enumerate(row):
            if sum(w for t, w in zip(TYPES, weights) if cell(t, z) == j) != p:
                raise ValueError("Observed law mismatch")
    if dot(weights, map(defier, TYPES)) > delta or dot(weights, map(direct, TYPES)) > epsilon:
        raise ValueError("Sensitivity cap exceeded")
    c = dot(weights, map(complier, TYPES))
    if c <= 0 or dot(weights, map(effect, TYPES)) != c*value:
        raise ValueError("Endpoint not attained")
    for column, rhs in zip(zip(*A), [side*effect(t) for t in TYPES] + [0, 0], strict=True):
        if dot(dual, column) < rhs:
            raise ValueError("Invalid dual inequality")
    if dual[-1] != side*value:
        raise ValueError("Nonzero optimality gap")


def interval(arms, delta, epsilon):
    arms, delta, epsilon, A = problem(arms, delta, epsilon)
    results = []
    for side in (-1, 1):
        obj = [Q(side*effect(t)) for t in TYPES] + [Q(0)]*2
        x, dual = simplex(A, obj)
        total = sum(x[:-2])
        result = {"value": str(side*dual[-1]),
                  "population": {''.join(map(str, t)): str(w/total)
                                 for t, w in zip(TYPES, x) if w},
                  "dual": list(map(str, dual))}
        verify(arms, delta, epsilon, side, result)
        results.append(result)
    return results


EXAMPLE = (("2/5", "3/10", "3/20", "3/20"),
           ("3/20", "3/20", "3/10", "2/5"))

if __name__ == "__main__":
    import json
    print(json.dumps(interval(EXAMPLE, "1/10", "1/20"), indent=2))
