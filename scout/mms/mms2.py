import numpy as np, time, itertools
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
def all_allocs(n,m):
    # array (n^m, m) of agent indices
    return np.array(np.meshgrid(*[np.arange(n)]*m,indexing='ij')).reshape(m,-1).T.astype(np.int8)
def minvals(V,AL,chunk=2_000_000):
    n,m=V.shape; out=np.empty(len(AL))
    for s in range(0,len(AL),chunk):
        a=AL[s:s+chunk]
        tot=np.full(len(a),np.inf)
        for i in range(n):
            vi=((a==i)*V[i]).sum(1)
            tot=np.minimum(tot,vi)
        out[s:s+chunk]=tot
    return out
def search(n,m,parts,AL=None,iters=500,cuts=40,M=2.0,timelimit=60,verbose=True,W0=None):
    if AL is None: AL=all_allocs(n,m)
    W=[] if W0 is None else list(W0)
    nv=n*m; best=None; rho=0
    for it in range(iters):
        K=len(W); N=nv+1+K*n
        r_i=[];c_i=[];d=[];lb=[];ub=[];R=0
        for i in range(n):
            for B in parts[i]:
                for gg in B: r_i.append(R);c_i.append(i*m+gg);d.append(1)
                lb.append(1);ub.append(1);R+=1
        for k,al in enumerate(W):
            for i in range(n): r_i.append(R);c_i.append(nv+1+k*n+i);d.append(1)
            lb.append(1);ub.append(np.inf);R+=1
            for i in range(n):
                for gg in np.where(al==i)[0]: r_i.append(R);c_i.append(i*m+gg);d.append(1)
                r_i.append(R);c_i.append(nv);d.append(-1)
                r_i.append(R);c_i.append(nv+1+k*n+i);d.append(M)
                lb.append(-np.inf);ub.append(M);R+=1
        A=coo_matrix((d,(r_i,c_i)),shape=(R,N)).tocsr()
        c=np.zeros(N);c[nv]=1
        integ=np.zeros(N);integ[nv+1:]=1
        res=milp(c,constraints=LinearConstraint(A,lb,ub),integrality=integ,bounds=Bounds(np.zeros(N),np.r_[np.ones(nv+1),np.ones(K*n)]),options=dict(disp=False,time_limit=timelimit))
        if res.x is None: print('milp fail',res.message); break
        V=res.x[:nv].reshape(n,m); rho=res.x[nv]
        mv=minvals(V,AL); top=np.argsort(-mv)[:cuts]
        val=mv[top[0]]
        if best is None or val<best[0]: best=(val,V.copy())
        if verbose: print(it,'K',K,'rho_lb',round(rho,6),'actual',round(val,6),'best',round(best[0],6),flush=True)
        if val<=rho+1e-9: break
        W.extend(AL[j] for j in top if mv[j]>rho+1e-9)
    return best,rho,W
