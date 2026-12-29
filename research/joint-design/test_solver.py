from itertools import product
from fractions import Fraction as R
from pathlib import Path
import json, random
from solve import analyze, saddle, dot

rng = random.Random(1976)
case = json.loads(Path(__file__).with_name("sensors.json").read_text())
out = analyze(case)
assert out['loss']['value'] == R(13,16)
assert out['regret']['value'] == R(15,32)
assert out['regret']['benchmark_credit'] == R(11,32)
assert len(out['plans']) == 8
for obj,x in [('loss',R(1,4)),('regret',R(3,8))]:
    r = out[obj]
    assert r['nature']==[R(5,8),R(3,8)]
    assert r['layer_marginal']==[R(13,16),R(3,16)]
    assert sum(a for a,h in zip(r['lottery'],out['plans']) if h['bundle']=='X')==x
    assert r['upper_tests']==[r['value']]*2
    assert r['lower_bounds'].count(r['value'])==2

# Compare against a second algorithm for two columns. A lower envelope
# of affine functions attains its maximum at an endpoint or crossing.
def envelope(m):
    tests={R(0),R(1)}
    for (x,y),(z,w) in product(m,repeat=2):
        if x-y != z-w:
            t=(w-y)/(x-y-z+w)
            if 0<t<1:
                tests.add(t)
    return max(min(x*t+y*(1-t) for x,y in m) for t in tests)

for _ in range(250):
    m = [[R(rng.randrange(-12,13),rng.randrange(1,6)) for _ in range(2)]
         for i in range(rng.randrange(1,8))]
    assert envelope(m)==saddle(m)[0]
# Redundant edges, tied priorities, and zero-mass states.
alt = dict(case, probabilities=['1/2','1/2',0], priority_edges=[[0,1],[1,0]])
assert analyze(alt)['regret']['value']==0
# On an antichain all three nonempty lower sets are present.
assert len(analyze(dict(case, priority_edges=[]))['lower_sets'])==3
# Two-feature AND gates and a constant feature. Check weak thresholds on
# ties by independently enumerating half-integer cuts outside the grid.
more = dict(case, bundles=[dict(name="G",cost=0,scores=[[1,1],[1,0],[0,1]]),
                           dict(name="K",cost=1,scores=[[],[],[]])])
z=analyze(more)
realized=set()
for t,u,d,e in product([R(i,2) for i in range(-1,5)],[R(i,2) for i in range(-1,5)],range(2),range(2)):
    realized.add(tuple(e if t<=a and u<=b else d for a,b in [(1,1),(1,0),(0,1)]))
assert realized=={p['policy'] for p in z['plans'] if p['bundle']=='G'}
assert z['loss']['value']==0
print('PASS exact sensors, 250 independent two-column comparisons, tied and incomparable priorities, zero mass, empty gates, two-coordinate weak thresholds')
