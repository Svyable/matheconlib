set -e
lean -j1 -DwarningAsError=true -o TwoSensors.olean TwoSensors.lean
echo "PASS TwoSensors"
(echo "import TwoSensors"; awk '/^(theorem|def|abbrev)/ {print "#print axioms TwoSensors."$2}' TwoSensors.lean) > CoreAudit.lean
lean -j1 CoreAudit.lean
leanchecker -v TwoSensors
echo "PASS replay TwoSensors"
leanchecker --fresh TwoSensors
echo "PASS fresh TwoSensors"
