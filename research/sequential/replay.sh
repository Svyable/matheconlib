#!/usr/bin/env bash
set -euo pipefail
base=MathEconLibExamples/Decision/Recovery
pkg=MathEconLibExamples.Decision.Recovery
rev=$(git rev-parse HEAD)
echo "Sequential acquisition HEAD $rev"
test "$rev" = "${GITHUB_SHA:-$rev}"
git diff --exit-code HEAD -- "$base" MathEconLib research/sequential lean-toolchain lake-manifest.json
(cd research/sequential; python3 verify_economics.py | diff -u economics.json -; python3 check_desk.py)
export LEAN_NUM_THREADS=2
lake build MathEconLib.Probability.FinDist.Expect Mathlib.Topology.Sion Mathlib.Data.Fintype.Sum
export PATH=$(lake env printenv PATH)
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
mkdir -p "$out/$base"
lean --version
for mod in LayerRegret OrderedDesign Acquisition AcquisitionGap OrderedAcquisition Pilot; do
  lean -j2 -DautoImplicit=false -Dlinter.mathlibStandardSet=true -DwarningAsError=true -o "$out/$base/$mod.olean" "$base/$mod.lean"
  echo "PASS $mod"
done
python3 research/sequential/audit.py
for mod in Acquisition AcquisitionGap OrderedAcquisition Pilot; do
  leanchecker -v "$pkg.$mod"
done
echo "Standard replay passed $rev"
leanchecker --fresh -v "$pkg.Pilot"
echo "Fresh replay passed $rev"
