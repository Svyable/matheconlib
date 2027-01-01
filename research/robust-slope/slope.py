"""Small-sample exact companion to RobustSlope. Uses integers or Fraction inputs.

Enumerates exceptional sets and so is intended for small numbers of bad records.
The identified slope set can be a disconnected union. None represents an
infinite endpoint. A physically open boundary is not imposed by this routine.
"""
from fractions import Fraction as F
from itertools import combinations, product


def staircase(n, k, length):
    if not (0 <= k and 2*k + 2 <= n and length > 0):
        raise ValueError("Need k >= 0, n >= 2*k+2 and a positive range")
    m = n - 2*k - 1
    q = (n-1) // m
    return tuple(F(length) * (i//m) / q for i in range(n))


def intervals(x, y, e, k):
    x, y, e = (tuple(map(F, t)) for t in (x, y, e))
    n = len(x)
    if len(y) != n or len(e) != n or k < 0 or any(a < 0 for a in e):
        raise ValueError("Check lengths, error radii and deletion budget")
    # Any explanation with fewer deletions can discard additional observations.
    pieces = set()
    for keep in combinations(range(n), max(n-k, 0)):
        lo = hi = None
        for i, j in product(keep, repeat=2):
            dx, dy = x[j]-x[i], y[j]-y[i]-e[i]-e[j]
            if dx == 0:
                if dy > 0:
                    break
                continue
            if dx > 0:
                lo = max(lo, dy/dx) if lo is not None else dy/dx
            else:
                hi = min(hi, dy/dx) if hi is not None else dy/dx
        else:
            if lo is None or hi is None or lo <= hi:
                pieces.add((lo, hi))
    result = []
    for lo, hi in sorted(pieces, key=lambda p: (p[0] is not None, p[0])):
        if result and (lo is None or result[-1][1] is None or lo <= result[-1][1]):
            prev, right = result.pop()
            hi = None if right is None or hi is None else max(hi, right)
            lo = prev
        result.append((lo, hi))
    return result


def center(pieces):
    if not pieces:
        raise ValueError("No compatible slope")
    left, right = pieces[0][0], pieces[-1][1]
    if left is None or right is None:
        raise ValueError("Unbounded slopes")
    return (left+right)/2, (right-left)/2


def check():
    def require(v, target):
        if v != target:
            raise AssertionError((v, target))
    x = staircase(4, 1, 3)
    require(x, (0, 1, 2, 3))
    require(staircase(6, 1, 3), (0, 0, 0, 3, 3, 3))
    y = (-4, 0, 0, -4)
    p = intervals(x, y, (1,)*4, 1)
    require(p, [(-2, -2), (2, 2)])
    require(center(p), (0, 2))
    require(intervals(x, [a+8 for a in y], (1,)*4, 1), p)
    require(intervals((0, 2), (1, 5), (0, 1), 0), [(F(3,2), F(5,2))])
    require(intervals((0, 0), (0, 4), (1, 1), 0), [])
    require(intervals((0, 0), (0, 4), (1, 1), 1), [(None, None)])
    require(intervals((), (), (), 0), [(None, None)])
    print("PASS exact response examples, offset shift, heterogeneous errors, empty and unbounded cases")
    print("Four settings", tuple(map(int,x)), "record", y)
    print("Feasible slopes {-2, 2}. Free radius 2. Feasible radius 4.")


if __name__ == "__main__":
    check()
