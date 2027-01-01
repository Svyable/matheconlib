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
        "shock_insurable_real_iff",
        "shock_insurable_iff",
        "omission_bound",
        "disjoint_omission_design",
        "shock_report_threshold",
        "two_asset_report_test",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        audit.check(Path(tmp))

    # Both sides of the triangle criterion are necessary. Compile the
    # independent modules in each order, removing the final donor only.
    prefix = [*audit.MODULES, audit.CLIENT]
    lower = "MathEconLibExamples.Choice.OmissionPacking"
    upper = "MathEconLibExamples.Choice.OmissionDesign"
    audit.CLIENT = "MathEconLibExamples.Choice.RescueTriangle"
    audit.DECLARATIONS = [
        "second_omission_bound",
        "triangle_omission_design",
        "shock_report_triangle",
        "shock_report_frontier",
        "fourth_report_saves_one",
    ]
    for first, donor, name in [
        (upper, lower, "second_omission_bound"),
        (lower, upper, "triangle_omission_design"),
    ]:
        audit.MODULES = [*prefix, first, donor]
        audit.REMOVE = name
        with tempfile.TemporaryDirectory() as tmp:
            audit.check(Path(tmp))
