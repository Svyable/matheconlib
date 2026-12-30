"""Finite arithmetic checks for the support-local slice comparison. No Lean claims."""
from itertools import product
X = list(product(range(2), repeat=2))
def idx(x):
    return X.index(tuple(x))
def meet(x,y):
    return idx(map(min,zip(X[x],X[y])))
def join(x,y):
    return idx(map(max,zip(X[x],X[y])))
def le(x,y):
    return all(a<=b for a,b in zip(X[x],X[y]))
def affiliated(f):
    return all(f[x]*f[y] <= f[meet(x,y)]*f[join(x,y)]
               for x,y in product(range(4),repeat=2))
def local(f,g):
    return all(not f[x] or (g[x]>=0 and all(not f[y] or not le(x,y) or g[x]<=g[y]
              for y in range(4))) for x in range(4))
def global_g(g):
    return all(g[x]>=0 and all(not le(x,y) or g[x]<=g[y] for y in range(4))
               for x in range(4))
def test_pair(f,g,i):
    def pin(x,t):
        z=list(X[x]);z[i]=t;return idx(z)
    for x,y in product(range(4),repeat=2):
        a,b=pin(x,0),pin(y,1)
        assert g[a]*f[a]*f[b] <= f[meet(a,b)]*g[join(a,b)]*f[join(a,b)]
    a,b,c,d=pin(0,0),pin(3,0),pin(0,1),pin(3,1)
    assert (g[a]*f[a]+g[b]*f[b])*(f[c]+f[d]) <= (f[a]+f[b])*(g[c]*f[c]+g[d]*f[d])
f=(1,0,0,1)
g=(1,-100,100,2)
assert affiliated(f) and local(f,g) and not global_g(g)
assert (g[0]*f[0]+g[1]*f[1],g[2]*f[2]+g[3]*f[3])==(1,2)
g_bad=(2,-100,100,1)
assert not local(f,g_bad) and g_bad[0]>g_bad[3]
count=strict=point=0
for f in product(range(3),repeat=4):
    if not affiliated(f): continue
    for g in product(range(-1,3),repeat=4):
        if not local(f,g): continue
        count+=1
        strict+=not global_g(g)
        for i in range(2):
            test_pair(f,g,i)
            point+=16
assert (count,strict,point)==(4572,3452,146304)
print(count,strict,point)
# Nonnegative payoff is needed for the pointwise four-function certificate as stated,
# not necessarily for the final normalized expectation theorem.
f=(1,1,1,2);g=(-1,)*4
assert affiliated(f)
assert g[1]*f[1]*f[2] > f[0]*g[3]*f[3]
