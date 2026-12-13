#!/usr/bin/env python3
"""Finite falsifier/positive controls for the cardinal Topkis bridge.

Exhaustively checks, over all small integer-valued tables, that
supermodularity implies quasisupermodularity (weak and strict clauses)
and increasing differences imply single crossing (weak and strict), and
that the two converse counterexamples in
MathEconLibTest/ComparativeStatics/Topkis.lean really separate the
notions. Guards raise explicitly so the checks survive `python3 -O`.
"""

import itertools


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# Diamond lattice Bool x Bool, encoded as 0..3 with bits (a, b).
PTS = [(a, b) for a in (0, 1) for b in (0, 1)]


def meet(p, q):
    return (min(p[0], q[0]), min(p[1], q[1]))


def join(p, q):
    return (max(p[0], q[0]), max(p[1], q[1]))


def supermodular(u):
    return all(u[x] + u[y] <= u[meet(x, y)] + u[join(x, y)] for x in PTS for y in PTS)


def quasisupermodular(u):
    weak = all(u[meet(x, y)] > u[x] or u[y] <= u[join(x, y)] for x in PTS for y in PTS)
    strict = all(u[meet(x, y)] >= u[x] or u[y] < u[join(x, y)] for x in PTS for y in PTS)
    return weak and strict


def increasing_differences(f):
    # f[(x, t)] with x, t in {0, 1}
    return all(
        f[(y, t)] - f[(x, t)] <= f[(y, tp)] - f[(x, tp)]
        for x in (0, 1) for y in (0, 1) if x <= y
        for t in (0, 1) for tp in (0, 1) if t <= tp
    )


def single_crossing(f):
    weak = all(
        f[(x, t)] > f[(y, t)] or f[(x, tp)] <= f[(y, tp)]
        for x in (0, 1) for y in (0, 1) if x <= y
        for t in (0, 1) for tp in (0, 1) if t <= tp
    )
    strict = all(
        f[(x, t)] >= f[(y, t)] or f[(x, tp)] < f[(y, tp)]
        for x in (0, 1) for y in (0, 1) if x <= y
        for t in (0, 1) for tp in (0, 1) if t <= tp
    )
    return weak and strict


def main():
    vals = (-2, -1, 0, 1, 2)
    n_super = n_id = 0
    for table in itertools.product(vals, repeat=4):
        u = dict(zip(PTS, table))
        if supermodular(u):
            n_super += 1
            check(quasisupermodular(u), f"supermodular not quasi: {table}")
        f = {(x, t): table[2 * x + t] for x in (0, 1) for t in (0, 1)}
        if increasing_differences(f):
            n_id += 1
            check(single_crossing(f), f"increasing differences not SC: {table}")
    check(n_super > 0 and n_id > 0, "positive controls vacuous")

    # Converse falsifiers, mirroring the Lean test file.
    diamond = {(a, b): 10 * a + 10 * b - 9 * (a & b) for a, b in PTS}
    check(quasisupermodular(diamond), "diamond should be quasisupermodular")
    check(not supermodular(diamond), "diamond should not be supermodular")

    shrinking = {(x, t): (1 if t else 10) if x else 0 for x in (0, 1) for t in (0, 1)}
    check(single_crossing(shrinking), "shrinkingGain should have single crossing")
    check(not increasing_differences(shrinking),
          "shrinkingGain should not have increasing differences")

    print(f"PASS topkis-bridge: {n_super} supermodular tables all quasisupermodular, "
          f"{n_id} increasing-differences tables all single-crossing, "
          "both converse falsifiers separate")


if __name__ == "__main__":
    main()
