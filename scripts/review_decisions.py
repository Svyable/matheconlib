"""Run from a built checkout with lake env python3 /path/to/review_decisions.py.

Pass module names as arguments to require them. Tests the decision modules present. Each control runs on a temporary copy
of the definitions in isolation. An error only counts if the numerical example
reduces to False. No edits to the checkout or dependence on the target proofs.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

directory = Path("MathEconLib/Decision")
models = {
    "NoisyAdvice": (
        "/-- The four policies",
        "", """
example : adviceLoss 9 1 (1 / 5) (1 / 5) = 1 := by norm_num [adviceLoss]
example : adviceLoss 9 1 1 1 = 0 := by norm_num [adviceLoss]
""", [
            ("forced following", "min ((1 - a) * p) (b * q) + min (a * p) ((1 - b) * q)", "a * p + b * q"),
        ]),
    "PaidReview": (
        "/-- The threshold policy",
        "", """
example : buyReview (fun _ : Unit ↦ 2) (fun _ ↦ 1 / 10) 10 () = true := by
  norm_num [buyReview]
example : buyReview (fun _ : Unit ↦ 0) (fun _ ↦ 0) 0 () = false := by
  norm_num [buyReview]
""", [
            ("fee per population", "mass z * fee < loss z", "fee < loss z"),
            ("buy on ties", "fee < loss z", "fee ≤ loss z"),
        ]),
    "AdviceExperiment": (
        "private theorem advicePart",
        "", """
example : (adviceChannel priorTest signalTest utilityTest 0 1 true).pmf true = 1 := by
  unfold adviceChannel
  split <;> simp only [FinDist.mixture_pmf, FinDist.pure_pmf]
  <;> simp only [signalPayoff, priorTest, signalTest, utilityTest, Fintype.sum_bool,
    FinDist.uniform_pmf, FinDist.pure_pmf] at *
  <;> norm_num at *
example : (adviceChannel priorTest signalTest utilityTest 0 0 true).pmf true = 1 := by
  unfold adviceChannel
  split <;> simp only [FinDist.mixture_pmf, FinDist.pure_pmf]
  <;> simp only [signalPayoff, priorTest, signalTest, utilityTest, Fintype.sum_bool,
    FinDist.uniform_pmf, FinDist.pure_pmf] at *
  <;> norm_num at *
example : adviceStake priorTest signalTest utilityTest true = 3 := by
  simp only [adviceStake, signalPayoff, priorTest, signalTest, utilityTest, Fintype.sum_bool,
    FinDist.uniform_pmf, FinDist.pure_pmf] at *
  norm_num
""", [
            ("swap flip rates on true reports", "mixture a ", "mixture b "),
            ("reverse preferred action", "false < signalPayoff π P u y true", "false > signalPayoff π P u y true"),
            ("wrong side of stake", "y i - signalPayoff π P u y (!i)", "y (!i) - signalPayoff π P u y i"),
        ]),
    "ReviewExperiment": (
        "/-- The incremental payoff",
        "private theorem bestTest (f : Bool → ℝ) :\n"
        "    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by\n"
        "  apply le_antisymm\n"
        "  · apply Finset.sup'_le\n"
        "    intro a _\n"
        "    cases a <;> simp\n"
        "  · exact max_le (Finset.le_sup' f (Finset.mem_univ false))\n"
        "      (Finset.le_sup' f (Finset.mem_univ true))\n",
        """
-- The fair screen leaves half the blind regret at each output. A null report has none.
example : reviewLoss priorTest signalTest utilityTest
    (fun _ ↦ FinDist.uniform) true = 1 := by
  simp only [reviewLoss, reportValue, bestTest, signalPayoff, priorTest,
    signalTest, utilityTest, Fintype.sum_bool, FinDist.finMixture_pmf,
    FinDist.uniform_pmf, FinDist.pure_pmf]
  norm_num
example : reviewLoss priorTest signalTest utilityTest
    (fun _ ↦ FinDist.pure false) true = 0 := by
  simp only [reviewLoss, reportValue, bestTest, signalPayoff, priorTest,
    signalTest, utilityTest, Fintype.sum_bool, FinDist.finMixture_pmf,
    FinDist.uniform_pmf, FinDist.pure_pmf]
  norm_num
-- Independent fair screen, review only on true. Gross 5/2 + 3/2, fee 1/2.
example : reviewedValue priorTest signalTest utilityTest (fun _ ↦ FinDist.uniform)
    1 (fun z : Bool ↦ z) = 7 / 2 := by
  simp only [reviewedValue, reportValue, reviewMass, bestTest, signalPayoff,
    priorTest, signalTest, utilityTest, Fintype.sum_bool, FinDist.finMixture_pmf,
    FinDist.uniform_pmf, FinDist.pure_pmf] at *
  norm_num
""", [
            ("add coarse payoff", "reportValue π P u y) -\n", "reportValue π P u y) +\n"),
            ("inflate report mass", "(M y).pmf z * (∑ θ", "(1 + (M y).pmf z) * (∑ θ"),
            ("unweighted charge", "reviewMass π P M z * fee", "fee"),
            ("free recovery", "reviewMass π P M z * fee", "0"),
            ("ignore routing", "(M y).pmf z * reportValue π P u y) - reviewMass", "reportValue π P u y) - reviewMass"),
        ]),
}

fixture = """
noncomputable def priorTest : FinDist Bool := FinDist.uniform
noncomputable def signalTest (s : Bool) := FinDist.pure s
def utilityTest (a s : Bool) : ℝ := if a = s then (if s then 6 else 4) else 0
"""

def check(path, source, label):
    path.write_text(source)
    result = subprocess.run(["lean", str(path)], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=120)
    if label is None:
        if result.returncode:
            raise RuntimeError(result.stdout)
        print(path.stem, "baseline passed", flush=True)
    elif result.returncode != 1 or "⊢ False" not in result.stdout or any(
            "unsolved goals" not in line for line in result.stdout.splitlines() if "error:" in line):
        raise RuntimeError(f"{label} survived or failed unexpectedly\n{result.stdout}")
    else:
        print(path.stem, "rejected", label, flush=True)

if set(sys.argv[1:]) - models.keys():
    raise SystemExit("Unknown required module")
count = 0
with tempfile.TemporaryDirectory(dir=".") as tmp:
    for name, (marker, helper, cases, changes) in models.items():
        module = directory / (name + ".lean")
        if not module.exists():
            if name in sys.argv[1:]:
                raise SystemExit(f"Required module {name} missing")
            continue
        head, found, _ = module.read_text().partition(marker)
        if not found:
            raise RuntimeError(f"missing marker in {name}")
        if name.endswith("Experiment"):
            head = head.replace("/-!", "import Mathlib.Tactic.NormNum\n\n/-!", 1)
            if name == "ReviewExperiment":
                head = (head.split("/-- This is the marginal")[0]
                        + head[head.index("/-- Optimal joint payoff"):head.index("/-- Recovering a signal")]
                        + head[head.index("/-- Net payoff"):])
            head += fixture
        source = head + helper + cases + "\nend MathEconLib.Decision\n"
        path = Path(tmp) / (name + ".lean")
        check(path, source, None)
        for label, old, new in changes:
            if source.count(old) != 1:
                raise RuntimeError(f"ambiguous mutation {label}")
            check(path, source.replace(old, new), label)
            count += 1
if not count:
    raise SystemExit("No decision modules found")
print(f"{count} mutations rejected")
