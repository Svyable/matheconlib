import numpy as np, math
from scipy import optimize
from numpy.polynomial.legendre import leggauss
def nodes(tlo, npan, deg):
    # panels geometric-ish: denser near 0 in t? integrand smooth; use uniform panels in t
    xg,wg=leggauss(deg)
    edges=np.concatenate([-np.geomspace(-tlo,1e-6,npan),[0.0]])
    T=[];W=[]
    for i in range(npan):
        a,b=edges[i],edges[i+1]
        T.append((b-a)/2*xg+(a+b)/2); W.append((b-a)/2*wg)
    return np.concatenate(T),np.concatenate(W)
def evalfam(a, ks, x, z, npan=200, deg=20, ulo=-45.0, check=True):
    q0=(1-z)/(1-x)
    t,wt=nodes(ulo/a,npan,deg); y=np.exp(t)
    lnQ=a*t; Ay=np.full_like(y,a)
    for i,k in enumerate(ks,1):
        lnQ=lnQ+k*(y**i-1); Ay=Ay+i*k*y**i
    if np.any(Ay<=0): return None
    s=x*y; G=q0*np.exp(lnQ)
    psi=s*(1+Ay)/Ay
    if check and (np.any(np.diff(psi)<=0) or psi[-1]>=1): return None
    Flow=np.dot(G,wt); Slow=np.dot(G*s,wt)
    Bv=np.dot((1-s/psi-np.log(psi))*G*Ay,wt)
    Fmid=(1-z)*(math.log(z/x)-math.log((1-z)/(1-x)))
    Smid=(1-z)*math.log((1-x)/(1-z))
    F=Flow+Fmid-math.log(z); S=Slow+Smid+1-z
    return 2*F/(S+Bv)
jo=[0.095412847191313230,0.0034331918146865968,0.000042063244380725156,0.027131876557804906,0.84530040073301205]
for npan,deg in [(50,10),(100,20),(400,30)]:
    print('jo',npan,deg,repr(evalfam(jo[0],jo[1:3],jo[3],jo[4],npan,deg)))
