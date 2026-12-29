#!/usr/bin/env bash
set -euo pipefail
root=$PWD
lake build MathEconLib.Probability.FinDist.Expect Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Option Mathlib.Tactic.Linarith
export LEAN_PATH="$root/research/MatchedMenu:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd research/MatchedMenu
lean --version
for m in MatchedMenu MatchedWelfare MatchedRounding; do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean -j2 -DwarningAsError=true Audit.lean | tee audit.out
python3 - <<'PY'
import re
names=[l.strip().split()[-1] for l in open('Audit.lean') if l.startswith('#print axioms')]
s=open("audit.out").read()
for name in names:
    m=re.search("'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert m,name
    assert set((m.group(1) or '').replace(',',' ').split()) <= {'propext','Classical.choice','Quot.sound'},name
print('Named audits passed',len(names))
PY
leanchecker -v --fresh MatchedRounding
