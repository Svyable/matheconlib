#!/usr/bin/env bash
set -euo pipefail
test "$(git -C "$ENERGY" rev-parse HEAD)" = "ced1d0ff724a568efef8c146be5d70d59104a608"
git -C "$ENERGY" diff --exit-code HEAD -- EnergyLib
cmp lean-toolchain "$ENERGY/lean-toolchain"
lake build MathEconLib.ForMathlib.Order.StrongSetOrder MathEconLibExamples.ComparativeStatics.PriceCut
lake env bash -eu <<'INNER'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 - "$work" <<'PYTHON'
import pathlib, re, sys
source = pathlib.Path("research/storage-bids/README.md").read_text()
blocks = re.findall(r"^### (\w+\.lean)\n\n```lean\n(.*?)^```\n", source, re.M | re.S)
if [n for n, _ in blocks] != ["StorageOrder.lean","Audit.lean","Mutants.lean","Replay.lean"]:
    sys.exit("Missing client source")
for name, body in blocks:
    (pathlib.Path(sys.argv[1])/name).write_text(body)
PYTHON
export LEAN_PATH="$work:$LEAN_PATH"
cd "$ENERGY"
for m in EnergyLib/Foundations/Planning EnergyLib/Foundations/Efficiency EnergyLib/Storage/Bids; do
  mkdir -p "$work/$(dirname "$m")"
  lean -DwarningAsError=true -DautoImplicit=false -o "$work/$m.olean" "$m.lean"
done
cd "$work"
lean -DwarningAsError=true -DautoImplicit=false -o StorageOrder.olean StorageOrder.lean
lean -DwarningAsError=true Audit.lean
lean -DwarningAsError=true Mutants.lean
leanchecker -v EnergyLib.Storage.Bids
leanchecker -v StorageOrder
lean -DwarningAsError=true --run Replay.lean
INNER
