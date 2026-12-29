"""Independent Fraction tests. No external packages required."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache
import random
from pathlib import Path
import json

def pure(c,p):
    f=Q(3,2)
    a,b=3*p,1-p
    return [(a+b)/2,f]+[c+((f if h else a)+(f if l else b))/2 for h,l in product((0,1),repeat=2)]

def minimax(lines):
    # Each row contains loss at p = 1/2 and p = 1. Enumerate every pair and
    # all crossings of the two affine loss coordinates on that line segment.
    value=min(max(pair) for pair in lines)
    for (x,y),(z,w) in combinations(lines,2):
        if x-y==z-w:
            continue
        t=(w-z)/(x-y-z+w)
        if 0<=t<=1:
            assert t*x+(1-t)*z==t*y+(1-t)*w
            value=min(value,t*x+(1-t)*z)
    return value

def pilot(c):
    lines=list(zip(pure(c,Q(1,2)),pure(c,Q(1))))
    v=minimax(lines)
    w=minimax([lines[i] for i in (0,1,2,5)])
    r=min(Q(1),Q(1,2)+2*c/3)
    mix=Q(2,3) if c<Q(3,4) else Q(0)
    assert v==min(pure(c,r))==Q(1,2)+r
    assert w==Q(3,2)
    assert (v==w)==(c>=Q(3,4))
    assert max((1-mix)*a+mix*b for a,b in zip(lines[0],lines[4]))==v
    assert w-v==w-min(pure(c,Q(1)))-(v-min(pure(c,Q(1))))
    return [str(x) for x in (c,v,w,w-v,mix,r)]

def test(seed):
    rng=random.Random(seed)
    # Up to two tests, two answers, three public states, two actions.
    states=range(3)
    U=[[Q(rng.randint(0,10)) for _ in range(2)] for x in states]
    D={(x,j):(Q(rng.randint(0,4),3),Q(rng.randint(0,4),4),rng.choice(states),rng.choice(states))
       for x in states for j in range(2)}
    @lru_cache(None)
    def enumerate_trees(n,x):
        result=[(v,()) for v in U[x]]
        if n:
            for j in range(2):
                c,p,y,z=D[x,j]
                for (a,r),(b,s) in product(enumerate_trees(n-1,y),enumerate_trees(n-1,z)):
                    sig=(j,)+r if r is not None and r==s else None
                    result.append((c+p*a+(1-p)*b,sig))
        return result
    @lru_cache(None)
    def bell(n,x):
        choices=[min(U[x])]
        if n:
            for j in range(2):
                c,p,y,z=D[x,j]
                choices.append(c+p*bell(n-1,y)[0]+(1-p)*bell(n-1,z)[0])
        return min(choices),choices
    def check(n,x,s):
        v,choices=bell(n,x)
        if not s:
            return min(U[x])-v,min(U[x])==v
        j=s[0]
        c,p,y,z=D[x,j]
        a,i=check(n-1,y,s[1:])
        b,k=check(n-1,z,s[1:])
        w=choices[1+j]-v
        return w+p*a+(1-p)*b,w==0 and (not p or i) and (p==1 or k)
    n,x=2,0
    vals=enumerate_trees(n,x)
    best=min(v for v,s in vals)
    fixed=min(v for v,s in vals if s is not None)
    assert best==bell(n,x)[0]
    assert (best==min(U[x]))==all(t>=min(U[x]) for t in bell(n,x)[1][1:])
    gaps=[check(n,x,s) for k in range(n+1) for s in product(range(2),repeat=k)]
    assert min(g for g,h in gaps)==fixed-best
    assert all((g==0)==h for g,h in gaps)
    assert (fixed==best)==any(h for g,h in gaps)
    return len(vals),fixed>best

if __name__=='__main__':
    grid=[pilot(Q(i,64)) for i in range(97)]
    results=[test(seed) for seed in range(500)]
    print(json.dumps(dict(prices=len(grid),sample_c_v_w_gain_mix_prior=grid[8],
        markets=len(results),enumerated_trees=sum(n for n,h in results),
        strict_gains=sum(h for n,h in results)),indent=2))
