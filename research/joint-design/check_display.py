"""Compare the offline display's JavaScript with independently solved games.
Needs Node. Minimal DOM for numerical checks, not a rendering test."""
from pathlib import Path
from fractions import Fraction as R
import json,subprocess
from solve import analyze
d=Path(__file__).resolve().parent
js=(d/'JointDesign.html').read_text().split('<script>')[1].split('</script>')[0]
stub="""
const items={mix:{value:8},price:{value:4}};
const document={getElementById:k=>items[k]??(items[k]={})};
"""
test="""
let results=[];
for(let n=0;n<16;n++){
 el('price').value=n;el('price').oninput();
 el('optL').onclick();results.push([el('x').textContent,el('loss').textContent]);
 el('optR').onclick();results.push([el('x').textContent,el('reg').textContent]);
}
el('reset').onclick();if (el('loss').textContent!='13/16') throw Error('reset');
console.log(JSON.stringify(results));
"""
got=json.loads(subprocess.check_output(['node','-e',stub+js+test],text=True))
case=json.loads((d/'sensors.json').read_text())
expected=[]
for n in range(16):
    case['bundles'][0]['cost']=str(R(n,16))
    result=analyze(case)
    for obj in ['loss','regret']:
        q=result[obj]['lottery']
        x=sum(mass for mass,p in zip(q,result['plans']) if p['bundle']=='X')
        expected.append([str(x),str(result[obj]['value'])])
assert got==expected
print('PASS JavaScript vs independent exact solver for 16 prices and both objectives')
