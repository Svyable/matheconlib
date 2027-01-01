#!/usr/bin/env bash
# Usage: bash replay.sh econ /path/to/matheconlib   or   bash replay.sh chem /path/to/FormalChem
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
case "${1:-}" in
  econ)
    rev=830ae6b911fd687c33b2ab08622a62d09da98cd5
    target=MathEconLib.Econometrics.Identification
    modules=(RobustSlope/Recovery RobustSlope/TrimmedDesign RobustSlope/Optimal RobustSlope/Selection Demand)
    audit=AuditEcon
    replay=(RobustSlope Demand)
    ;;
  chem)
    rev=0f47d9e3f78fde66016814cc2162f1d185449d44
    target=FormalChem.ChemicalEngineering.FilmInterfacialResistance
    modules=(RobustSlope/Recovery Film)
    audit=AuditChem
    replay=(RobustSlope Film)
    ;;
  *) echo "Use econ or chem and a pinned checkout" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/RobustSlope"
cd "$2"
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code HEAD -- .
lake exe cache get
lake build "$target"
lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))' > "$out/path"
prefix=$(lake env lean --print-prefix)
export PATH="$prefix/bin:$PATH"
export LEAN_PATH="$out:$(cat "$out/path")"
cd "$src"
lean --version
for f in "${modules[@]}"; do
  echo "checking $f"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
done
lean -DwarningAsError=true "$audit.lean" | tee "$out/axioms"
python3 check_axioms.py "$audit.lean" "$out/axioms"
leanchecker --verbose "${replay[@]}"
python3 check_design.py
python3 slope.py
