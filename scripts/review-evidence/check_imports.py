"""Check compiled references and scoped repair reports independently, offline.

Run python scripts/review-evidence/check_imports.py scan.json SHA256 plan.json
after review.py scan. Use a trusted receipt. A plan contains nonempty "edges"
pairs [caller, callee] of fully qualified Lean names, plus optional "repairs"
entries {"report": PATH, "head": SHA, "main": SHA} from Svyable/500 #623.
Supply independently observed revisions. Check only reports with a declared
scope and matching pins. A passing report says nothing about paths outside
its scope. Source pins and compiled snapshots are separate evidence, with
no claim that the former produced the latter. Never writes or runs Git.
"""
import argparse
import json
from pathlib import Path

from review import read, require


def check(snapshot, plan):
    declarations = snapshot["declarations"]
    require(plan["edges"], "no expected references")
    for caller, callee in plan["edges"]:
        a, b = declarations[caller], declarations[callee]
        require(a["module"] != b["module"], "same module " + caller)
        require(not a["extraAxioms"] and not b["extraAxioms"], "extra axioms")
        require(callee in (a["bodyUses"] or []), "missing body reference " + callee)
        print("Body reference", caller, "->", callee)
    for entry in plan.get("repairs", []):
        report = json.loads(Path(entry["report"]).read_text(encoding="utf-8"))
        require(report["scope_count"] > 0, "empty repair scope")
        for key in ("head", "main"):
            pin = entry[key]
            require(isinstance(pin, str) and pin and
                    pin == report["expected_" + key] == report["observed_" + key],
                    "revision mismatch " + key)
        require(report["cas"] == "MATCH", "stale repair")
        require(report["unresolved_file_conflicts"] == [], "unresolved paths")
        require(report["unsafe_protected_conflicts"] == [], "protected conflict")
        for path, receipt in report["protected_receipts"].items():
            require(receipt["unchanged"] is True and
                    receipt["before"] == receipt["after"], "unverified path " + path)
        print("Scoped repair checks passed", entry["report"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan")
    parser.add_argument("receipt")
    parser.add_argument("plan")
    args = parser.parse_args()
    try:
        check(read(args.scan, args.receipt),
              json.loads(Path(args.plan).read_text(encoding="utf-8")))
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.error(str(exc))
