#!/usr/bin/env python3
"""Exact two-window, one-shared-regime post/cross certificate; no market data."""
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Optional


def evaluate(a: Q, b: Q, c: Q, x: Q) -> Q:
    return a * (1 - x) ** 2 + 2 * b * x * (1 - x) + c * x**2


def violation(a: Q, b: Q, c: Q) -> Optional[Q]:
    """None iff the Bernstein quadratic is nonnegative everywhere on [0, 1]."""
    if a < 0:
        return Q(0)
    if c < 0:
        return Q(1)
    if b >= 0 or b * b <= a * c:
        return None
    t = -b / c if c > 0 else (a + 1) / (-2 * b)
    return t / (1 + t)


@dataclass(frozen=True)
class Input:
    p0: Q
    p1: Q
    q0: Q
    q1: Q
    early: Q
    late: Q
    fallback: Q
    cross: Q = Q(0)

    def __post_init__(self) -> None:
        if any(not isinstance(v, (int, Q)) for v in vars(self).values()):
            raise TypeError("Use integers or Fraction, never floating point.")
        if any(not 0 <= v <= 1 for v in (self.p0, self.p1, self.q0, self.q1)):
            raise ValueError("Fill probabilities must be in [0, 1].")

    def value(self, p: Q, q: Q) -> Q:
        return p * self.early + (1 - p) * (q * self.late + (1 - q) * self.fallback)

    def gap(self, x: Q) -> Q:
        return self.value((1 - x) * self.p0 + x * self.p1,
                          (1 - x) * self.q0 + x * self.q1) - self.cross

    def coefficients(self) -> tuple[Q, Q, Q]:
        a = self.value(self.p0, self.q0) - self.cross
        b = (self.value(self.p0, self.q1) + self.value(self.p1, self.q0)) / Q(2)
        c = self.value(self.p1, self.q1) - self.cross
        return a, b - self.cross, c

    def certify(self) -> tuple[str, Optional[tuple[Q, Q]], Optional[tuple[Q, Q]]]:
        """Recommendation and counterexamples to post and cross, respectively."""
        a, b, c = self.coefficients()
        no_post = violation(a, b, c)
        no_cross = violation(-a, -b, -c)
        action = (
            "tie in every regime" if no_post is None and no_cross is None else
            "post (weakly dominates)" if no_post is None else
            "cross (weakly dominates)" if no_cross is None else "no uniform decision"
        )
        return (
            action,
            None if no_post is None else (no_post, self.gap(no_post)),
            None if no_cross is None else (no_cross, self.gap(no_cross)),
        )


def client(loss: Q) -> Input:
    return Input(Q(0), Q(1), Q(0), Q(1), Q(1, 8), Q(1, 8) - loss, Q(1, 8))


if __name__ == "__main__":
    for loss in (Q(1, 4), Q(1, 2), Q(5, 2)):
        result, no_post, no_cross = client(loss).certify()
        print(f"late-fill loss {loss}: {result}")
        for label, witness in (("post", no_post), ("cross", no_cross)):
            if witness is not None:
                x, gap = witness
                print(f"  {label} fails at regime {x}; post-minus-cross gap = {gap}")
