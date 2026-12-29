#!/usr/bin/env bash
set -euo pipefail
revision=$(git rev-parse HEAD)
echo "$revision"
test "${CHECK_SHA:-$revision}" = "$revision"
git diff --exit-code HEAD -- MathEconLibExamples/Decision/Recovery MathEconLib lean-toolchain lake-manifest.json
lake build MathEconLib.Probability.FinDist.Expect
export PATH="$(lake env printenv PATH)"
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
dir=MathEconLibExamples/Decision/Recovery
mkdir -p "$out/$dir"
for mod in SharedGate Conflict; do
  lean -j2 -Dlinter.unusedFintypeInType=true -DwarningAsError=true -DautoImplicit=false -o "$out/$dir/$mod.olean" "$dir/$mod.lean"
done
cat > "$out/Audit.lean" <<'EOF'
import MathEconLibExamples.Decision.Recovery.Conflict
#print axioms SharedGate.repair
#print axioms SharedGate.exactPrice
#print axioms SharedGate.reliefGap
#print axioms SharedGate.reliefPrice
#print axioms SharedGate.smallBlock
#print axioms SharedGate.sharpBlock
#print axioms SharedGate.pairAccounting
#print axioms SharedGate.menuPrice
#print axioms SharedGate.reviewCell
EOF
lean "$out/Audit.lean" | tee "$out/check"
python3 - "$out/check" <<'PY'
import re,sys
expected={"SharedGate."+name for name in ("repair","exactPrice","reliefGap","reliefPrice","smallBlock","sharpBlock","pairAccounting","menuPrice","reviewCell")}
found=set()
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line.strip())
    assert m,line
    found.add(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line
assert found==expected,found
PY
for mod in SharedGate Conflict; do
  leanchecker -v "MathEconLibExamples.Decision.Recovery.$mod"
done
python3 scripts/verify_price.py
