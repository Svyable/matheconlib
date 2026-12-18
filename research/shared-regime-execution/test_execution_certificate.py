import itertools
import unittest
from fractions import Fraction as Q

from execution_certificate import Input, client, evaluate, violation


class CertificateTests(unittest.TestCase):
    def test_all_signs_against_exact_vertex(self):
        for a, b, c in itertools.product(map(Q, range(-5, 6)), repeat=3):
            quadratic = a - 2 * b + c
            points = [Q(0), Q(1)]
            if quadratic > 0:
                vertex = (a - b) / quadratic
                if 0 <= vertex <= 1:
                    points.append(vertex)
            safe = min(evaluate(a, b, c, x) for x in points) >= 0
            x = violation(a, b, c)
            self.assertEqual(x is None, safe)
            if x is not None:
                self.assertTrue(0 <= x <= 1)
                self.assertLess(evaluate(a, b, c, x), 0)

    def test_endpoint_false_positive(self):
        bad = client(Q(5, 2))
        self.assertEqual(bad.gap(Q(0)), Q(1, 8))
        self.assertEqual(bad.gap(Q(1)), Q(1, 8))
        self.assertEqual(bad.gap(Q(1, 2)), Q(-1, 2))
        self.assertEqual(bad.certify()[0], "no uniform decision")

    def test_rectangular_false_negative(self):
        tight = client(Q(1, 2))
        self.assertEqual(tight.certify()[0], "post (weakly dominates)")
        self.assertEqual(tight.gap(Q(1, 2)), 0)
        self.assertEqual(tight.value(Q(0), Q(1)), Q(-3, 8))

    def test_gap_formula_and_decisions(self):
        grid = (Q(0), Q(1, 3), Q(1))
        for p0, p1, q0, q1 in itertools.product(grid, repeat=4):
            case = Input(p0, p1, q0, q1, Q(-2), Q(2), Q(-1), Q(1, 2))
            for x in grid:
                self.assertEqual(case.gap(x), evaluate(*case.coefficients(), x))
        self.assertEqual(Input(0, 1, 0, 1, 1, 1, 1, 2).certify()[0],
                         "cross (weakly dominates)")
        self.assertEqual(Input(0, 1, 0, 1, 1, 1, 1, 1).certify()[0],
                         "tie in every regime")
        with self.assertRaises(ValueError):
            Input(0, Q(3, 2), 0, 1, 1, 1, 1)
        with self.assertRaises(TypeError):
            Input(0.0, 1, 0, 1, 1, 1, 1)


if __name__ == "__main__":
    unittest.main()
