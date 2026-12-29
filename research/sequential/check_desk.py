from verify_economics import *
import subprocess
src=(Path(__file__).parent/'PilotDesk.html').read_text().split('<script>')[1].split('</script>')[0]
pre="""const nodes={fee:{value:8}}, document={getElementById:id=>nodes[id]??(nodes[id]={}),querySelectorAll:()=>[]};"""
post="""
let R=[]; for(let i=0;i<=96;i++){el('fee').value=i;draw();R.push([el('c').textContent,el('v').textContent,el('g').textContent,el('rows').innerHTML.match(/<td>[0-9/]+<.td>/g).map(x=>x.slice(4,-5))])}
console.log(JSON.stringify(R))
"""
data=json.loads(subprocess.check_output(['node','-e',pre+src+post],text=True))
for i,(fee,v,g,rows) in enumerate(data):
    c=Q(i,64)
    m=pilot(c)
    assert [fee,v,g]==[m[j] for j in [0,1,3]]
    assert list(map(Q,rows))==[z for row in zip(*[pure(c,p) for p in [Q(1,2),Q(1),Q(m[-1])]]) for z in row]
print('PASS all 97 pilot prices, all 1746 payoff cells')
