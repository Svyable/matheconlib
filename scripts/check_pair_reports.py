# SPDX-License-Identifier: Apache-2.0
"""Test both directions of each pair-rescue criterion in the finance client."""

from pathlib import Path
import tempfile

import check_exact_targets as audit


if __name__ == "__main__":
    prefix = "MathEconLibExamples.Choice."
    removals = [
        (prefix + count + "Report" + side, f"{count.lower()}_report_{side.lower()}")
        for count in ("Five", "Six", "Seven")
        for side in ("Bound", "Design")
    ]
    audit.MODULES = [
        *audit.MODULES,
        audit.CLIENT,
        prefix + "CommittedClearing",
        prefix + "RescueCover",
        prefix + "PairSupports",
        *(module for module, _ in removals),
    ]
    audit.CLIENT = prefix + "PairReports"
    audit.DECLARATIONS = [
        "pair_supports",
        "report_hits_le",
        "report_triples",
        "report_cover_of_slots",
        *(name for _, name in removals),
        "five_report_budget_iff",
        "six_report_budget_iff",
        "seven_report_budget_iff",
        "seven_report_rounding_gap",
        "seven_node_budget_iff",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        audit.check(Path(tmp), removals)

    # Keep the economic example independent of the unit-model test. Its
    # routed reduction and the integer rounding obstruction are both needed.
    unit = audit.CLIENT
    routed = prefix + "RoutedRescue"
    audit.MODULES.extend([unit, routed])
    audit.CLIENT = prefix + "RoutedExample"
    audit.DECLARATIONS = [
        "routed_rescue_iff",
        "crossAssetNext",
        "crossAssetRoute",
        "cross_asset_loop_free",
        "cross_asset_pair_budget_iff",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        audit.check(Path(tmp), [
            (routed, "routed_rescue_iff"),
            (unit, "seven_report_rounding_gap"),
        ])
