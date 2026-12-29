#!/usr/bin/env bash
set -euo pipefail
git rev-parse HEAD
lake build MathEconLib.Probability.FinDist.Expect
export PATH="$(lake env printenv PATH)"
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
dir=MathEconLibExamples/Decision/Recovery
mkdir -p "$out/$dir"
for mod in SharedGate Conflict; do
  lean -j2 -DwarningAsError=true -DautoImplicit=false -o "$out/$dir/$mod.olean" "$dir/$mod.lean"
done
cat > "$out/Audit.lean" <<'EOF'
import MathEconLibExamples.Decision.Recovery.Conflict
#print axioms SharedGate.repair
#print axioms SharedGate.exactPrice
#print axioms SharedGate.reliefGap
#print axioms SharedGate.reliefPrice
EOF
lean "$out/Audit.lean" | tee "$out/check"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/check")" = 4
for mod in SharedGate Conflict; do
  leanchecker -v "MathEconLibExamples.Decision.Recovery.$mod"
done
python3 scripts/verify_price.py
