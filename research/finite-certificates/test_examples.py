"""Exact finite checks accompanying the written arguments."""
from fractions import Fraction as Q
from itertools import product
import unittest

from auction import implement


class Examples(unittest.TestCase):
    def test_cut_uses_actual_law(self):
        correlated = {(0, 0): "1/2", (1, 1): "1/2"}
        independent = {t: "1/4" for t in product(range(2), repeat=2)}
        target = {(i, a): "3/4" if a else 0 for i, a in product(range(2), repeat=2)}
        self.assertEqual(implement(correlated, target),
                         {"cut": {(0, 1), (1, 1)}, "demand": Q(3, 4), "capacity": Q(1, 2)})
        self.assertIn("allocation", implement(independent, target))
        for i in range(2):
            target[i, 1] = "1/2"
        self.assertEqual(implement(correlated, target)["allocation"][1, 1], (Q(1, 2), Q(1, 2)))

    def test_flow_against_all_cuts(self):
        law = {(0, 0): Q(1, 8), (0, 1): Q(3, 8), (1, 0): Q(1, 4), (1, 1): Q(1, 4)}
        types = list(product(range(2), repeat=2))
        for values in product([0, Q(1, 2), 1], repeat=4):
            target = dict(zip(types, values))
            def passes(cut):
                left = sum(m*target[u] for t, m in law.items() for u in enumerate(t) if u in cut)
                right = sum(m for t, m in law.items() if cut.intersection(enumerate(t)))
                return left <= right
            cuts = ({u for u, b in zip(types, bits) if b} for bits in product(range(2), repeat=4))
            self.assertEqual("allocation" in implement(law, target), all(map(passes, cuts)))

    def test_time_zero_lottery(self):
        beta, budget = Q(1, 2), 1
        actions = [(0, 0), (2, 4)]
        stationary = [(c/(1-beta), r/(1-beta)) for c, r in actions]
        alpha = budget / stationary[1][0]
        self.assertEqual((alpha, alpha*stationary[1][1]), (Q(1, 4), 2))
        self.assertEqual(max(r for c, r in stationary if c <= budget), 0)
        self.assertTrue(all(r == 2*c for c, r in actions))

    def test_single_decision_lottery(self):
        actions = [(0, 0), (2, 4)]
        self.assertEqual(max(r for c, r in actions if c <= 1), 0)
        self.assertEqual(tuple(Q(c+r, 2) for c, r in zip(*actions)), (1, 2))

    def test_shared_row_parameter(self):
        # Under the common parameter the uniform initial law is invariant.
        for theta in (Q(k, 8) for k in range(9)):
            pg = theta/2 + (1-theta)/2
            self.assertEqual(pg, Q(1, 2))
            self.assertEqual(pg/(1-Q(1, 2)), 1)
        # Independent rows can both jump to the good state or both to the bad state.
        self.assertEqual((Q(1, 2) + sum_tail(0), Q(1, 2) + sum_tail(1)),
                         (Q(1, 2), Q(3, 2)))


def sum_tail(reward):
    beta = Q(1, 2)
    return beta*reward/(1-beta)
