#!/usr/bin/env bash
set -euo pipefail
d=research/joint-design
rev=$(git rev-parse HEAD)
test "$rev" = "${GITHUB_SHA:-$rev}"
echo "Joint design HEAD $rev"
git diff --exit-code HEAD -- MathEconLib MathEconLibExamples "$d" lake-manifest.json lean-toolchain
( cd "$d"; python3 test_solver.py; python3 check_display.py; python3 solve.py | diff -u solution.json - )
export LEAN_NUM_THREADS=2
lake build MathEconLib.Probability.FinDist.Expect Mathlib.Topology.Sion Mathlib.Tactic.NormNum
export PATH=$(lake env printenv PATH)
tmp=$(mktemp -d)
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
lean --version
cp "$d/TwoSensors.lean" "$d/core.sh" "$tmp/"
( cd "$tmp"; export LEAN_PATH="$tmp"; bash core.sh )
dir=MathEconLibExamples/Decision
mkdir -p "$tmp/$dir/Recovery"
for name in SharedGate FeaturePruning LayerRegret FeatureChoice OrderedDesign Adaptation JointScreen JointValue SensorPrice; do
  m=$dir/Recovery/$name
  if [[ "$name" = FeaturePruning ]]; then m=$dir/$name; fi
  lean -j2 -DwarningAsError=true -DautoImplicit=false -Dlinter.mathlibStandardSet=true -o "$tmp/$m.olean" "$m.lean"
  echo "PASS $name"
done
python3 "$d/audit.py"
( cd "$tmp"
  printf 'import MathEconLibExamples.Decision.Recovery.JointValue\nimport MathEconLibExamples.Decision.Recovery.SensorPrice\n' > JointReplay.lean
  lean -j2 -DwarningAsError=true -o JointReplay.olean JointReplay.lean
  leanchecker --fresh -v JointReplay
)
echo "PASS joint design fresh replay $rev"
