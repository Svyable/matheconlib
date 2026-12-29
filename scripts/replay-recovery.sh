#!/usr/bin/env bash
set -euo pipefail
root=MathEconLibExamples/Decision/Recovery
pkg=MathEconLibExamples.Decision.Recovery
list=(SharedGate Conflict Profiles Value Dokukin Faden Irrigation)
rev=$(git rev-parse HEAD)
echo "Recovery revision $rev"
git diff --exit-code HEAD -- "$root" lake-manifest.json lean-toolchain MathEconLib
export LEAN_NUM_THREADS=2
lake build MathEconLib.Probability.FinDist.Expect
export PATH=$(lake env printenv PATH)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
mkdir -p "$out/$root"
lean --version
fail=0
for mod in "${list[@]}"; do
  echo "Checking $mod"
  lean -j2 -DwarningAsError=true -DautoImplicit=false -o "$out/$root/$mod.olean" "$root/$mod.lean" || fail=1
done
test "$fail" = 0
python3 - "$root" "$out" <<'PY'
from pathlib import Path
import re,sys,subprocess
root=Path(sys.argv[1])
names=[]
imports=[]
for p in sorted(root.glob('*.lean')):
    s=p.read_text()
    imports.append("import "+'.'.join(p.with_suffix('').parts))
    ns=re.findall(r'^namespace (\S+)',s,re.M)
    assert len(set(ns))==1,(p,ns)
    names.extend(ns[0]+'.'+n for n in re.findall(r'^(?:theorem|lemma) (\S+)',s,re.M))
assert len(imports)==7 and len(set(names))==len(names)>0
p=Path(sys.argv[2])/'Axioms.lean'
p.write_text('\n'.join(imports+['#print axioms '+n for n in names])+'\n')
s=subprocess.check_output(['lean','-j2','-DwarningAsError=true',str(p)],text=True)
print(s)
seen=re.findall(r"'([^']+)' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)",s)
assert sorted(seen)==sorted(names), (set(names)-set(seen))
allowed={'Classical.choice','Quot.sound','propext'}
for a in re.findall(r'axioms: \[([^\]]*)\]',s):assert set(a.replace(',',' ').split())<=allowed,a
print('Named axiom checks passed',len(names))
PY
for mod in "${list[@]}"; do
  leanchecker -v "$pkg.$mod"
done
echo "All recovery modules replayed $rev"
