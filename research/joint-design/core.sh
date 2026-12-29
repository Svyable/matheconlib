set -e
lean -j1 -DwarningAsError=true -o TwoSensors.olean TwoSensors.lean
echo "PASS TwoSensors"
(echo "import TwoSensors"; awk '/^(theorem|def|abbrev)/ {print "#print axioms TwoSensors."$2}' TwoSensors.lean) > CoreAudit.lean
lean -j1 CoreAudit.lean >core-audit.log
cat core-audit.log
python3 - <<'PY'
import re,pathlib
s = pathlib.Path("core-audit.log").read_text()
checks = re.findall(r"'(TwoSensors[.]\w+)' (?:depends on axioms|does not depend on any axioms)",s)
assert len(set(checks)) == 19
for group in re.findall(r"axioms: \[([^\]]*)\]",s):
    assert set(group.replace(","," ").split()) <= {"propext","Quot.sound","Classical.choice"}
PY
leanchecker -v TwoSensors
echo "PASS replay TwoSensors"
leanchecker --fresh TwoSensors
echo "PASS fresh TwoSensors"
