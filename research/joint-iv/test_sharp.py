"""Small exact sensitivity regressions. Run with python3 -B -m unittest discover -s research/joint-iv."""
from copy import deepcopy
import unittest

from sharp import EXAMPLE, interval, verify


class BinaryBounds(unittest.TestCase):
    def test_together(self):
        for delta, epsilon, want in [
                (0, 0, ["1/4", "1/4"]),
                ("1/10", 0, ["0", "2/5"]),
                (0, "1/20", ["1/8", "3/8"]),
                ("1/10", "1/20", ["-1/10", "1/2"])]:
            with self.subTest(delta=delta, epsilon=epsilon):
                ans = interval(EXAMPLE, delta, epsilon)
                self.assertEqual([r["value"] for r in ans], want)

    def test_same_contrasts_different_cells(self):
        other = (("7/10", 0, "3/10", 0), ("1/5", "1/10", "7/10", 0))
        self.assertEqual([r["value"] for r in interval(other, "1/10", "1/20")],
                         ["0", "1/10"])
        with self.assertRaisesRegex(ValueError, "No population"):
            interval(other, 0, 0)

    def test_perfect_compliance(self):
        perfect = ((1, 0, 0, 0), (0, 0, 0, 1))
        self.assertEqual([r["value"] for r in interval(perfect, 1, "1/20")], ["19/20", "1"])

    def test_corrupted_certificates(self):
        lower, _ = interval(EXAMPLE, "1/10", "1/20")
        for field in ("dual", "population", "value"):
            bad = deepcopy(lower)
            if field == "dual":
                bad[field][6] = "-1"
            elif field == "population":
                bad[field].clear()
            else:
                bad[field] = "0"
            with self.assertRaises(ValueError):
                verify(EXAMPLE, "1/10", "1/20", -1, bad)

    def test_invalid_input(self):
        for arms, d, e in [(EXAMPLE, "2", 0), (EXAMPLE, 0, 0.1),
                           (EXAMPLE[::-1], 0, 0), (((1, 1, 1, 1),)*2, 1, 1)]:
            with self.assertRaises(ValueError):
                interval(arms, d, e)
