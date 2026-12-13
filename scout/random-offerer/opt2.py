import numpy as np, sys
from scipy import optimize
from param2 import evalfam, jo
def neg(p,K):
    a=p[0];ks=p[1:1+K];x=p[1+K];z=p[2+K]
    if not(0<x<z<1) or a<=0.01: return 10
    r=evalfam(a,ks,x,z,60,16)
    return 10 if r is None or not np.isfinite(r) else -r
best={}
p=list(jo)
for K in range(2,8):
    p0=p[:1+K-1]+[0.0]+p[K:] if K>2 else list(jo)
    for rep in range(4):
        res=optimize.minimize(neg,p0,args=(K,),method='Nelder-Mead',options=dict(maxiter=40000,maxfev=40000,xatol=1e-13,fatol=1e-15,adaptive=True))
        p0=list(res.x)
    p=p0
    v=evalfam(p[0],p[1:1+K],p[1+K],p[2+K],400,30)
    print(K,repr(v),'gain',v-2.17276852308452,[float(c) for c in p],flush=True)
