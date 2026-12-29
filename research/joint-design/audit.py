"""Run with LEAN_PATH including the built modules. Only public declarations are counted."""
from pathlib import Path
import subprocess,re,sys
src=Path(__file__).resolve().parents[2]/'MathEconLibExamples/Decision/Recovery'
mods=['OrderedDesign','Adaptation','JointScreen','JointValue','SensorPrice']
pkg='MathEconLibExamples.Decision.Recovery.'
names=[]
commands="module\n"+''.join(f'import {pkg}{m}\n' for m in mods)
for m in mods:
    s=(src/(m+'.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
    ns=re.search(r'^namespace (\S+)',s,re.M)[1]
    names.extend(ns+'.'+x for x in re.findall(r'^(?:theorem|lemma|abbrev|(?:noncomputable )?def) (\S+)',s,re.M))
commands+=''.join('#print axioms '+x+'\n' for x in names)
p=subprocess.run(['lean','-j1','-DwarningAsError=true','--stdin'],text=True,input=commands,stdout=subprocess.PIPE)
print(p.stdout,flush=True)
p.check_returncode()
seen=re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",p.stdout)
assert len(names)>0 and sorted(names)==sorted(seen),(names,seen)
for ax in re.findall(r'axioms: \[([^\]]*)\]',p.stdout):
    assert set(ax.replace(' ','').split(','))<={'Classical.choice','propext','Quot.sound'}
print(len(names),'public declarations audited',flush=True)
for mod in mods:
    subprocess.run(['leanchecker','-v',pkg+mod],check=True)
    print("PASS kernel replay",mod,flush=True)
