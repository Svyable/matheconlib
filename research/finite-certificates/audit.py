"""Replay public theorem checks after building the corresponding example modules."""
import pathlib
import re
import subprocess

modules = [
    "Auction.InterimCuts", "Decision.BrierGarbling", "DynamicProgramming.OccupancyError",
    "DynamicProgramming.OfflineSupport", "DynamicProgramming.OneBudget",
    "Econometrics.JointIVBounds", "Finance.CappedExecution",
    "Matching.AssignmentPrices", "RevealedPreference.CycleRepair",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
commands, names = [], []
for m in modules:
    commands.append("import MathEconLibExamples." + m)
    path = pathlib.Path("MathEconLibExamples", *m.split(".")).with_suffix(".lean")
    source = path.read_text()
    namespace, = re.findall(r"^namespace (MathEconLib\.Examples\.\w+)$", source, re.M)
    declarations = re.findall(r"^theorem (\w+)", source, re.M)
    if not declarations or re.search(r"\b(sorry|admit|native_decide|axiom)\b", source):
        raise SystemExit(f"Check declarations in {path}")
    names += [namespace + "." + decl for decl in declarations]
commands += ["#print axioms " + name for name in names]
result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], text=True,
                        input="\n".join(commands) + "\n", stdout=subprocess.PIPE)
print(result.stdout)
result.check_returncode()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                  result.stdout)
if sorted(name for name, _ in rows) != sorted(names):
    raise SystemExit("Incomplete axiom report")
for name, raw in rows:
    extra = {a.strip() for a in raw.split(",") if a.strip()} - allowed
    if extra:
        raise SystemExit(f"Unexpected axioms in {name}: {extra}")
print(f"Checked {len(names)} public theorems with standard axioms only.")
