import numpy as np, ctypes, sys, json, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
sys.path.insert(0,'/home/user/scout/c'); from ev import maxmin4, maxmin3, mms4
_b=ctypes.CDLL('/home/user/scout/c/libblk.so')
def exists_alloc(good):
    g=np.ascontiguousarray(good,dtype=np.uint8); n,M=g.shape; m=M.bit_length()-1
    return _b.exists_alloc(g.ctypes.data_as(ctypes.c_void_p),n,m)
def bits(m):
    M=1<<m; return ((np.arange(M)[:,None]>>np.arange(m))&1).astype(np.float64)
def lp(L, parts, n, m, Bm):
    # L: bool n x M ; minimize rho
    nv=n*m; rows=[];cols=[];vals=[]; r=0
    for i in range(n):
        idx=np.where(L[i])[0]
        for S in idx:
            items=np.where(Bm[S]>0)[0]
            rows+= [r]*(len(items)+1); cols+= list(i*m+items)+[nv]; vals+=[1.0]*len(items)+[-1.0]; r+=1
    Aub=csr_matrix((vals,(rows,cols)),shape=(r,nv+1)); bub=np.zeros(r)
    Ae=[];be=[]
    for i in range(n):
        for B in parts[i]:
            row=np.zeros(nv+1); row[[i*m+g for g in B]]=1; Ae.append(row); be.append(1.0)
    c=np.zeros(nv+1); c[nv]=1
    res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=np.array(Ae),b_eq=be,bounds=[(0,None)]*nv+[(0,None)],method='highs')
    if res.x is None: return None, np.inf
    return res.x[:nv].reshape(n,m), res.x[nv]
def minimize_L(L0, rng, sums=None):
    L=L0.copy(); n,M=L.shape
    cand=list(zip(*np.where(L)))
    # try removing high-value pairs last? random order
    rng.shuffle(cand)
    good=~L
    for (i,S) in cand:
        good[i,S]=True
        if exists_alloc(good): good[i,S]=False
    return ~good
def step(V, parts, rng, tol=1e-9, delta=0.0):
    n,m=V.shape; Bm=bits(m); sums=V@Bm.T
    rho=None
    # current f: smallest threshold t such that {sums<=t} blocks -> compute by checking with L0 at levels
    vals=np.unique(np.round(sums.ravel(),12))
    lo,hi=0,len(vals)-1
    while lo<hi:
        mid=(lo+hi)//2
        if not exists_alloc(~(sums<=vals[mid]+tol)): hi=mid
        else: lo=mid+1
    f=vals[lo]
    L0=sums<=f+tol+delta
    L=minimize_L(L0,rng)
    V2,rho2=lp(L,parts,n,m,Bm)
    return f,V2,rho2,int(L.sum())
if __name__=='__main__':
    d=json.load(open(sys.argv[1])); seed=int(sys.argv[2]); iters=int(sys.argv[3])
    types=d.get('types'); U=np.array(d['U'],float); parts=d['parts']
    if types is not None: U=U[types]; parts=[parts[t] for t in types]
    n,m=U.shape
    T=np.array([sum(U[i,B].sum() for B in parts[i][:1]) for i in range(n)])
    V=U/T[:,None]
    rng=np.random.default_rng(seed); best=(9,None)
    for it in range(iters):
        delta=float(rng.choice([0.0,0.005,0.01,0.02,0.04,0.08]))
        f,V2,rho2,nl=step(V,parts,rng,delta=delta)
        if f<best[0]-1e-12: best=(f,V.copy())
        print(it,'delta',delta,'f',round(f,9),'lp',round(rho2,9),'|L|',nl,'best',round(best[0],9),flush=True)
        if rho2<f-1e-10: V=V2
        json.dump(dict(f=float(best[0]),V=best[1].tolist(),parts=[[list(map(int,b)) for b in P] for P in parts]),open(f'seqlp_{seed}.json','w'))
