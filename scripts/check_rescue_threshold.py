# SPDX-License-Identifier: Apache-2.0
"""Replay the simultaneous-shock consumer and test removal of its cover criterion."""

from pathlib import Path
import tempfile

import check_exact_targets as audit


if __name__ == "__main__":
    audit.MODULES = [
        *audit.MODULES,
        audit.CLIENT,
        "MathEconLibExamples.Choice.CommittedClearing",
        "MathEconLibExamples.Choice.RescueCover",
    ]
    audit.CLIENT = "MathEconLibExamples.Choice.RescueReportThreshold"
    audit.REMOVE = "shock_insurable_iff"
    audit.DECLARATIONS = [
        "ShockInsurable",
        "shock_insurable_iff",
        "omission_bound",
        "disjoint_omission_design",
        "shock_report_threshold",
        "two_asset_report_test",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        audit.check(Path(tmp))
