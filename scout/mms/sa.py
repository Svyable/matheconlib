import sys, numpy as np, math, time, json
sys.path.insert(0,'/home/user/scout/c'); from ev import maxmin4, countfeas, mms4, maxmin3, countfeas3
def run(m, types, T, seed, iters, out, init=None):
    rng=np.random.default_rng(seed)
    nt=len(set(types))
    sizes=[m//4+(1 if k< m%4 else 0) for k in range(4)]
    def randpart():
        perm=rng.permutation(m); P=[];s=0
        for z in sizes: P.append(list(perm[s:s+z])); s+=z
        return P
    parts=[randpart() for _ in range(nt)]
    U=np.zeros((nt,m),dtype=np.int64)
    for t in range(nt):
        for B in parts[t]:
            cuts=np.sort(rng.choice(np.arange(1,T),len(B)-1,replace=False)) if len(B)>1 else []
            vals=np.diff(np.r_[0,cuts,T]); U[t,B]=vals
    if init is not None:
        U=np.array(init['U'],dtype=np.int64); parts=[[list(b) for b in P] for P in init['parts']]
    def E(U):
        V=U[types]
        if len(types)==3: f=maxmin3(V); c=countfeas3(V,f)
        else: f=maxmin4(V); c=countfeas(V,f)
        return f+c/2**m, f
    e,f=E(U); best=(e,f,U.copy(),parts)
    tau0=float(__import__("os").environ.get("TAU","0.05")); t0=time.time()
    for it in range(iters):
        tau=tau0*(1-it/iters)+1e-3
        t=rng.integers(nt)
        if rng.random()<0.15:
            b1,b2=rng.choice(len(types),2,replace=False); B1=parts[t][b1]; B2=parts[t][b2]
            i1=rng.integers(len(B1)); i2=rng.integers(len(B2)); g=B1[i1]; h=B2[i2]
            D=int(U[t,h]-U[t,g])  # B1 gains D after swap, B2 loses D
            B1n=B1[:i1]+[h]+B1[i1+1:]; B2n=B2[:i2]+[g]+B2[i2+1:]
            Uo=U.copy()
            ks=[k for k in B1n if k!=h]; ls=[l for l in B2n if l!=g]
            if not ks or not ls: continue
            k=ks[rng.integers(len(ks))]; l=ls[rng.integers(len(ls))]
            if U[t,k]-D<0 or U[t,l]+D<0: continue
            U[t,k]-=D; U[t,l]+=D
            e2,f2=E(U)
            if e2<=e or rng.random()<math.exp(-(e2-e)/tau):
                e,f=e2,f2; parts[t][b1]=B1n; parts[t][b2]=B2n
                if e<best[0]: best=(e,f,U.copy(),[[list(b) for b in P] for P in parts])
            else: U[:]=Uo
            continue
        B=parts[t][rng.integers(len(types))]
        if len(B)<2: continue
        g,h=rng.choice(B,2,replace=False); d=int(rng.integers(1,max(4,T//40)))
        if U[t,g]<d: continue
        U[t,g]-=d; U[t,h]+=d
        e2,f2=E(U)
        if e2<=e or rng.random()<math.exp(-(e2-e)/tau):
            e,f=e2,f2
            if e<best[0]: best=(e,f,U.copy(),[[list(b) for b in P] for P in parts])
        else:
            U[t,g]+=d; U[t,h]-=d
        if it%2000==0:
            print(f'm{m} types{types} seed{seed} it{it} f/T={f}/{T} best={best[1]}/{T}={best[1]/T:.5f} {time.time()-t0:.0f}s',flush=True)
            json.dump(dict(m=m,types=list(map(int,types)),T=T,f=int(best[1]),U=best[2].tolist(),parts=[[list(map(int,b)) for b in P] for P in best[3]]),open(out,'w'))
    return best
if __name__=='__main__':
    m=int(sys.argv[1]); types=np.array(json.loads(sys.argv[2])); T=int(sys.argv[3]); seed=int(sys.argv[4]); iters=int(sys.argv[5])
    init=json.load(open(sys.argv[6])) if len(sys.argv)>6 else None
    run(m,types,T,seed,iters,f'sa_{m}_{"".join(map(str,types))}_{seed}.json',init)
