"""Extract one foreign example and its axiom audit into a clean build directory."""
from pathlib import Path
import re
import runpy
import sys

source = Path(__file__).resolve().parent
client, audit, folder = sys.argv[1:]
out = Path(folder)
doc = (source / (client + ".md")).read_text()
blocks = re.findall(r"^```lean\n(.*?)^```$", doc, flags=re.MULTILINE | re.DOTALL)
for module, code in zip([client, audit], blocks, strict=True):
    (out / (module + ".lean")).write_text(code)
scan = runpy.run_path(str(source.parents[1] / "scripts/check-proof-integrity.py"))["proof_holes"]
for path in sorted(out.rglob("*.lean")):
    if holes := scan(path.read_text()):
        raise SystemExit(f"Unexpected proof placeholders in {path}: {holes}")
    print("Checked for proof holes", path.relative_to(out))
