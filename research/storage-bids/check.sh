#!/usr/bin/env bash
set -euo pipefail
test "$(git -C "$ENERGY" rev-parse HEAD)" = "ced1d0ff724a568efef8c146be5d70d59104a608"
git -C "$ENERGY" diff --exit-code HEAD -- EnergyLib
cmp lean-toolchain "$ENERGY/lean-toolchain"
lake build MathEconLib.ForMathlib.Order.StrongSetOrder
lake env bash -eu <<'INNER'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp research/storage-bids/*.lean "$work/"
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
