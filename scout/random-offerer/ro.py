import numpy as np, math
def ratio(s, w):
    """s increasing atoms in (0,1), w masses sum 1. Buyer: truncated equal revenue, eps < s[0].
    Returns (R, F, S, B)."""
    G = np.cumsum(w); C = np.cumsum(w*s)
    m = len(s)
    sn = np.append(s[1:], 1.0)
    F = float(np.sum(G*np.log(sn/s)))
    S = float(np.sum(w*(1-s)))
    # upper envelope of lines y = G_k b - C'_k where line k is G_k*(b - s_k)
    # buyer value b offering p=s_k gets (b - s_k)G_k ; GFT = b G_k - C_k
    # hull over lines with slope G_k, intercept -G_k s_k; plus zero line
    hull = []  # indices; -1 means zero line
    # lines sorted by slope increasing; zero line slope 0 first
    slopes = [0.0]+list(G); inter=[0.0]+list(-G*s)
    idx=[-1]+list(range(m))
    def xint(i,j):  # x where lines i,j (positions in lists) intersect
        return (inter[i]-inter[j])/(slopes[j]-slopes[i])
    H=[]
    for t in range(len(slopes)):
        if H and slopes[t]==slopes[H[-1]]:
            if inter[t] <= inter[H[-1]]: continue
            H.pop()
        while len(H)>=2 and xint(H[-2],H[-1]) >= xint(H[-1],t): H.pop()
        H.append(t)
    # breakpoints
    B=0.0
    lo=s[0]
    for h in range(len(H)):
        a = xint(H[h-1],H[h]) if h>0 else -np.inf
        bb = xint(H[h],H[h+1]) if h+1<len(H) else np.inf
        a=max(a,lo); bb=min(bb,1.0)
        if bb<=a: continue
        t=H[h]
        if idx[t]<0: continue
        k=idx[t]; g=G[k]; c=C[k]
        B += g*math.log(bb/a) - c*(1/a-1/bb)
    # atom at b=1
    vals=[slopes[t]*1.0+inter[t] for t in H]
    t=H[int(np.argmax(vals))]
    if idx[t]>=0:
        k=idx[t]; B += G[k]-C[k]
    return 2*F/(S+B), F, S, B
