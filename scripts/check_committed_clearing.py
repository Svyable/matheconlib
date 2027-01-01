# SPDX-License-Identifier: Apache-2.0
"""Run the exact-target replay harness one step further down the import chain."""

from pathlib import Path
import tempfile

import check_exact_targets as audit


if __name__ == "__main__":
    audit.MODULES = [*audit.MODULES, audit.CLIENT]
    audit.CLIENT = "MathEconLibExamples.Choice.CommittedClearing"
    audit.REMOVE = "exact_target_budget_iff"
    audit.DECLARATIONS = [
        "AdaptiveBudget",
        "CommittedBudget",
        "StableInterior",
        "adaptive_budget_iff",
        "committed_stable",
        "committedFunding",
        "committedFunding_le",
        "committedFunding_clears",
        "committed_budget_iff",
        "commitment_multiplier_iff",
        "one_shortfall_budgets",
        "commitment_multiplier_sharp",
        "interior_commitment_impossible",
        "ReportedBudget",
        "one_shortfall_report_iff",
        "one_shortfall_report_capacity",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        audit.check(Path(tmp))
