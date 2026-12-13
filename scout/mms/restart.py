import numpy as np, sys, json, time
from seqlp import step
def randinst(n,m,ntypes,rng):
    sizes=[m//n+(1 if k<m%n else 0) for k in range(n)]
    tparts=[];tV=[]
    for t in range(ntypes):
        perm=rng.permutation(m); P=[];s=0
        for z in sizes: P.append([int(x) for x in perm[s:s+z]]); s+=z
        v=np.zeros(m)
        for B in P: v[B]=rng.dirichlet(np.full(len(B),float(rng.choice([0.5,1,2]))))
        tparts.append(P); tV.append(v)
    types=[k*ntypes//n for k in range(n)]
    return np.array([tV[t] for t in types]), [tparts[t] for t in types]
if __name__=='__main__':
    n,m,ntypes,seed,secs=map(int,sys.argv[1:6]); rng=np.random.default_rng(seed)
    best=(9,None,None); t0=time.time(); R=0
    while time.time()-t0<secs:
        V,parts=randinst(n,m,ntypes,rng); R+=1; prev=9
        for it in range(40):
            f,V2,rho2,nl=step(V,parts,rng)
            if f<best[0]-1e-12:
                best=(f,V.copy(),parts)
                json.dump(dict(f=float(f),V=V.tolist(),parts=parts),open(f'rs_{n}_{m}_{ntypes}_{seed}.json','w'))
            if rho2>=f-1e-10: break
            V=V2
        if R%20==0: print(f'restarts {R} best {best[0]:.6f} {time.time()-t0:.0f}s',flush=True)
    print('done best',best[0])
