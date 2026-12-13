import numpy as np, sys, json, time
from seqlp import step
d=json.load(open(sys.argv[1])); seed=int(sys.argv[2]); secs=int(sys.argv[3]); rng=np.random.default_rng(seed)
types=d['types']; U=np.array(d['U'],float); P0=d['parts']
nt=len(P0); T=np.array([U[t,P0[t][0]].sum() for t in range(nt)]); V0=U/T[:,None]
best=(9,None); t0=time.time(); R=0
while time.time()-t0<secs:
    Vt=V0.copy(); parts=[[list(b) for b in P] for P in P0]
    for _ in range(rng.integers(1,4)):
        t=rng.integers(nt); b1,b2=rng.choice(len(parts[t]),2,replace=False)
        B1,B2=parts[t][b1],parts[t][b2]
        if len(B1)<2: continue
        i=rng.integers(len(B1)); g=B1.pop(i); B2.append(g)
        # rebalance by redrawing values in the two bundles
        for B in (B1,B2):
            if B: Vt[t,B]=rng.dirichlet(np.ones(len(B))*2)
    V=Vt[types]; pp=[parts[t] for t in types]; R+=1
    for it in range(40):
        f,V2,rho2,nl=step(V,pp,rng)
        if f<best[0]-1e-12:
            best=(f,V.copy()); json.dump(dict(f=float(f),V=V.tolist(),parts=pp),open(f'hop_{seed}.json','w'))
        if rho2>=f-1e-10: break
        V=V2
    if R%20==0: print(f'hops {R} best {best[0]:.6f} {time.time()-t0:.0f}s',flush=True)
