# Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact aggregate Cournot regret threshold (standard-library Python).

Try the synthetic two-date example:
  python3 scripts/cournot_regret_threshold.py --firms 2 --slope 1 --bound 1/2

Or pass a UTF-8 CSV path (use '-' for stdin), with this header:
  total,intercept
  2,11/4
  4,17/4

For each date, inverse demand is intercept minus slope times industry output.
The slope is positive and shared across dates. There must be at least one
date; quantities are nonnegative. All numbers are exact rationals. The test
uses cumulative, not average, regret versus a fixed nonnegative quantity,
with realized rivals held fixed and untruncated demand. Firms may have
different unknown convex nondecreasing costs, constant through time.
"""
from argparse import ArgumentParser, RawDescriptionHelpFormatter
from csv import DictReader
from fractions import Fraction
import json
from pathlib import Path
import sys


def threshold(firms, slope, rows):
    """Return the sharp bound, maximizing cut, and an attaining marginal cost."""
    if firms < 1 or slope <= 0 or not rows:
        raise ValueError("require positive firms and slope and at least one date")
    if any(total < 0 for total, _ in rows):
        raise ValueError("aggregate quantities must be nonnegative")

    z = [Fraction(total, firms) for total, _ in rows]
    p = [intercept - slope * total for total, intercept in rows]
    m = sum(z) / len(rows)
    mean_p = sum(p) / len(rows)
    # G(x) = Σ (x-z_t)(p_t-b*x) is a concave quadratic on [0,m].
    x = max(Fraction(0), min(m, (mean_p + slope * m) / (2 * slope)))
    bound = sum((x - zi) * (pi - slope * x) for zi, pi in zip(z, p))
    cost = max(Fraction(0), mean_p - slope * m)
    return bound, x, cost


def read_rows(stream):
    reader = DictReader(stream)
    if not reader.fieldnames or not {"total", "intercept"} <= set(reader.fieldnames):
        raise ValueError("CSV must have 'total' and 'intercept' columns")
    return [(Fraction(row["total"]), Fraction(row["intercept"])) for row in reader]


def main():
    parser = ArgumentParser(description=__doc__, formatter_class=RawDescriptionHelpFormatter)
    parser.add_argument("csv", nargs="?", help="CSV path, or '-' for stdin; omit for synthetic data")
    parser.add_argument("--firms", required=True, type=int)
    parser.add_argument("--slope", required=True, type=Fraction)
    parser.add_argument("--bound", type=Fraction, help="optional common cumulative regret bound")
    args = parser.parse_args()

    try:
        if args.csv is None:
            rows = [(Fraction(2), Fraction(11, 4)), (Fraction(4), Fraction(17, 4))]
        elif args.csv == "-":
            rows = read_rows(sys.stdin)
        else:
            with Path(args.csv).open(encoding="utf-8", newline="") as stream:
                rows = read_rows(stream)
        bound, cut, cost = threshold(args.firms, args.slope, rows)
    except (OSError, ValueError, TypeError, ZeroDivisionError) as error:
        parser.error(str(error))

    result = {
        "synthetic": args.csv is None,
        "dates": len(rows),
        "minimum_cumulative_regret": str(bound),
        "maximizing_cut_quantity_per_firm": str(cut),
        "attaining_common_marginal_cost": str(cost),
    }
    if args.bound is not None:
        result["tested_bound"] = str(args.bound)
        result["rationalizable"] = args.bound >= bound
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
