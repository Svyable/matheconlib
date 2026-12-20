#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')"
cd "$(dirname "$0")"
if [[ -n "${GITHUB_SHA:-}" ]]; then
  test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?run under lake env}"
flags=(-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
lean "${flags[@]}" -o "$out/TradeReal.olean" TradeReal.lean
lean "${flags[@]}" -o "$out/TradeRealTest.olean" TradeRealTest.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
import pathlib, re, sys
expected = set("dsic_comap cross cover posted_balanced posted_dsic posted_ir dominated loss_iff capacity one_bound attain frontier".split())
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    item = re.fullmatch(r"'MathEconLib\.Mechanism\.BilateralTrade\.(\w+)' depends on axioms: \[(.*)\]", line)
    if not item or item[1] not in expected:
        raise SystemExit(f"Unexpected audit output {line!r}")
    expected.remove(item[1])
    if set(item[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom in {line}")
if expected:
    raise SystemExit(f"Missing proofs {expected}")
print("Checked 12 real-valued declarations")
PY
leanchecker -v TradeReal
leanchecker -v TradeRealTest
