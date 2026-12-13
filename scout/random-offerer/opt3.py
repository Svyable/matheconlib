import numpy as np, math
from scipy import optimize
from param2 import nodes, jo
KN=np.array([-1500.,-800,-400,-200,-100,-50,-25,-12,-6,-3,-1.5,-0.7,-0.3,0.0])
def lnQ_pl(t, c):
    # A_pl(t)= piecewise linear through (KN, c), constant c[0] below KN[0]; lnQ_pl(t)=int_0^t A_pl
    # cumulative integral from 0 backwards
    out=np.zeros_like(t); A=np.interp(t,KN,c)
    # integral of pw-linear from t to 0
    seg=np.concatenate([[ -np.inf],KN])
    cum=np.zeros(len(KN)) # int_{KN[i]}^{0} A
    for i in range(len(KN)-2,-1,-1):
        cum[i]=cum[i+1]+(KN[i+1]-KN[i])*(c[i]+c[i+1])/2
    j=np.searchsorted(KN,t,side='right')-1  # KN[j]<=t<KN[j+1]
    res=np.empty_like(t)
    below=j<0
    res[below]=-(cum[0]+(KN[0]-t[below])*c[0])
    jj=j[~below]; tt=t[~below]; Aj=A[~below]
    res[~below]=-(cum[jj]-(tt-KN[jj])*(c[jj]+Aj)/2)
    return res, A
def evalg(a,k1,k2,c,x,z,npan=300,deg=12,tlo=-2500.0):
    q0=(1-z)/(1-x)
    t,wt=nodes(tlo,npan,deg); y=np.exp(t)
    lp,Ap=lnQ_pl(t,c)
    lnQ=a*t+k1*(y-1)+k2*(y*y-1)+lp; Ay=a+k1*y+2*k2*y*y+Ap
    tc=np.concatenate([-np.geomspace(-tlo,1e-9,4000),[0.0]]); yc=np.exp(tc)
    Ac=a+k1*yc+2*k2*yc*yc+np.interp(tc,KN,c)
    if np.any(Ac<=0.002) or np.any(Ac>2.0): return None
    if lnQ[0] > -32: return None
    s=x*y; G=q0*np.exp(lnQ)
    lnpsi=math.log(x)+t+np.log((1+Ay)/Ay)
    if np.any(np.diff(lnpsi)<=0) or lnpsi[-1]>=0: return None
    Flow=np.dot(G,wt); Slow=np.dot(G*s,wt)
    Bv=np.dot((1-Ay/(1+Ay)-lnpsi)*G*Ay,wt)
    Fmid=(1-z)*(math.log(z/x)-math.log((1-z)/(1-x)))
    Smid=(1-z)*math.log((1-x)/(1-z))
    return 2*(Flow+Fmid-math.log(z))/(Slow+Smid+1-z+Bv)
if __name__!="__main__": pass
if __name__=='__main__':
    c0=np.zeros(len(KN))
    print('base',repr(evalg(*jo[:3],c0,*jo[3:])))
    def neg(p):
        a,k1,k2=p[:3];c=np.array(p[3:3+len(KN)]);x,z=p[-2:]
        if not(0<x<z<1) or a<=0.01: return 10
        r=evalg(a,k1,k2,c,x,z)
        return 10 if r is None or not np.isfinite(r) else -r
    p0=list(jo[:3])+list(c0)+list(jo[3:])
    for rep in range(5):
        res=optimize.minimize(neg,p0,method='Nelder-Mead',options=dict(maxiter=60000,maxfev=60000,xatol=1e-13,fatol=1e-15,adaptive=True))
        p0=list(res.x); print(rep,-res.fun,flush=True)
    p=p0
    print('fine',repr(evalg(p[0],p[1],p[2],np.array(p[3:3+len(KN)]),p[-2],p[-1],1500,30)))
    print([float(v) for v in p])
    np.save('opt3_p.npy',np.array(p))
