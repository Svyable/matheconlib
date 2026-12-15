"""Integer cross-check of the stochastic Bellman bound on two-state models."""
from itertools import product


def check():
    count = tight = certified = extra = 0
    for p in product(range(3), repeat=4):  # probability of high state in halves
        k = max(abs(p[i] - p[j]) for i in (0, 1) for j in (2, 3))
        for r in product((-1, 0, 1), repeat=4):
            for b in (1, 2, 3):  # discount in quarters
                # Return eight times the action gap times denominator w,
                # assuming the high minus low continuation value is z/w.
                def gap(i, j, z, w):
                    return 8 * w * (r[i] - r[j]) + b * (p[i] - p[j]) * z

                # Solve the two fixed-point equations under each policy,
                # retaining a policy greedy at its own value.
                for i, j in product((0, 1), (2, 3)):
                    z, w = 8 * (r[j] - r[i]), 8 - b * (p[j] - p[i])
                    if gap(i, i ^ 1, z, w) >= 0 and gap(j, j ^ 1, z, w) >= 0:
                        break
                else:
                    raise AssertionError((p, r, b))

                for y in range(-3, 4):
                    q = [8 * a + b * t * y for a, t in zip(r, p)]
                    delta = abs(8 * y - max(q[2:]) + max(q[:2]))
                    for i in (0, 2):
                        a = i if q[i] >= q[i+1] else i+1
                        j = a ^ 1
                        observed = q[a] - q[j]
                        rhs = b * abs(p[a] - p[j]) * delta
                        loss = abs(w * observed - gap(a, j, z, w))
                        assert loss * (8 - b * k) <= rhs * w
                        count += 1
                        tight += loss > 0 and loss * (8 - b * k) == rhs * w
                        if observed * (8 - b * k) >= rhs:
                            assert gap(a, j, z, w) >= 0
                            certified += 1
                            extra += observed * (8 - b * 2) < rhs
    return count, tight, certified, extra


if __name__ == "__main__":
    result = check()
    print("comparisons, positive equalities, certified, extra from mixing", result)
    assert result == (275562, 21836, 190534, 9728)
