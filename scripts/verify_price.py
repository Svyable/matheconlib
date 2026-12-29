"""Independent integer checks. All cases synthetic."""
from itertools import product, combinations
from fractions import Fraction as F

def solve(x,p,c):
    n,d=len(x),len(x[0])
    I=range(n)
    positives=[i for i in I if p[i]]
    edges=set()
    for i in I:
        if p[i]: continue
        supports=[[k for k in positives if x[k][j]<=x[i][j]] for j in range(d)]
        for w in product(*supports):
            edges.add(frozenset((i,*w)))
    edges={e for e in edges if not any(f<e for f in edges)}
    def loss(D): return sum(c[i] for i in D)
    def errors(t):return {i for i in I if all(a<=b for a,b in zip(t,x[i]))!=p[i]}
    levels=[sorted(set(z)|{max(z)+1}) for z in zip(*x)]
    grid=min((loss(errors(t)),t) for t in product(*levels))
    hits=[]
    for size in range(n+1):
        for S in combinations(I,size):
            D=set(S)
            if not all(D&e for e in edges):continue
            t=tuple(min((x[k][j] for k in positives if k not in D),default=max(levels[j])) for j in range(d))
            assert errors(t)<=D
            hits.append((loss(D),S))
    assert min(hits)[0]==grid[0]
    return grid, sorted(map(sorted,edges)),min(hits)

if __name__=='__main__':
    ntests=0
    for d in range(3):
        for x in product(list(product(range(2),repeat=d)),repeat=3):
            for p in product([False,True],repeat=3):
                for c in [(1,1,1),(0,1,2),(2,3,4)]:
                    solve(x,p,c)
                    ntests+=1
    print(ntests,'table, target and cost combinations checked')
    for d in range(1,8):
        x=[tuple(int(i!=j) for j in range(d)) for i in range(d)]+[(0,)*d]
        assert solve(x,[True]*d+[False],[1]*(d+1))[1]==[list(range(d+1))]
    print('Sharp examples through dimension seven')
    x=[(0,2),(2,0),(1,1),(0,1)]
    print('Relief decisions',solve(x,[1,1,0,0],[5,4,3,3]))
