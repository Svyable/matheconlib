import numpy as np, math, sys
sys.path.insert(0,'/home/user/scout'); from ro import ratio
a=0.095412847191313230;k1=0.0034331918146865968;k2=0.000042063244380725156;x=0.027131876557804906;z=0.84530040073301205
q0=(1-z)/(1-x)
def Gf(s):
    if s<=x: y=s/x; return q0*y**a*math.exp(k1*(y-1)+k2*(y*y-1))
    if s<z: return (1-z)/(1-s)
    return 1.0
for N,lo in [(2000,-300),(8000,-400),(20000,-500)]:
    u=np.linspace(lo,math.log(z),N)
    grid=np.exp(u)
    Gv=np.array([Gf(t) for t in grid]); Gv[-1]=1.0
    # discretize: atoms at grid points with G(atom_k)=Gv[k] -> mass increments; this rounds seller UP (lower cost? atom at right endpoint of cell)
    w=np.diff(np.concatenate([[0],Gv]))
    print(N,lo,ratio(grid,w)[0])
