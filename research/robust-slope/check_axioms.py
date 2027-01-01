"""Fail closed on unexpected Lean axioms, absent declaration reports or diagnostic output."""
from pathlib import Path
import sys,re
names=re.findall(r'^#print axioms (\S+)$', Path(sys.argv[1]).read_text(),re.M)
out=Path(sys.argv[2]).read_text()
if not names or 'error:' in out or 'warning:' in out:
    raise SystemExit('empty audit or Lean diagnostics')
for name in names:
    hit=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",out)
    if not hit:
        if "'"+name+"' does not depend on any axioms" in out:continue
        raise SystemExit('no report for '+name)
    foreign={s.strip() for s in hit.group(1).split(',')}-{'propext','Classical.choice','Quot.sound'}
    if foreign:raise SystemExit('unexpected axioms '+repr(foreign))
print('PASS',len(names),'named axiom audits')
