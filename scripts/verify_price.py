"""Independent integer checks. All cases synthetic."""
from itertools import product, combinations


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

def menu(x, u, weights):
    actions = range(len(u[0]))
    levels = [sorted(set(z) | {max(z)+1}) for z in zip(*x)]
    best = None
    for lo, hi in product(actions, repeat=2):
        delta = [v[hi]-v[lo] for v in u]
        p = [g > 0 for g in delta]
        cost = [abs(g)*w for g,w in zip(delta, weights)]
        grid, _, cover = solve(x, p, cost)
        value = sum(w * max(v[lo], v[hi]) for w,v in zip(weights,u)) - cover[0]
        def payoff(t):
            return sum(w * v[hi if all(l <= r for l,r in zip(t,row)) else lo]
                       for w,v,row in zip(weights,u,x))
        assert value == payoff(grid[1]) == max(map(payoff,product(*levels)))
        if best is None or value > best[0]:
            best = value, lo, hi, grid[1]
    return best

if __name__ == '__main__':
    n = 0
    for x in ([(0,), (1,), (2,)], [(0,1),(1,0),(0,0)], [(),(),()]):
        for gains in product([-1,0,1], repeat=3):
            for review in [-1,0,1]:
                for weights in ([1,1,1],[2,0,1]):
                    menu(x,[(0,g,review) for g in gains],weights)
                    n += 1
    print(n, 'joint menus with 9 ordered pairs each')
    x = [(0,), (1,), (2,)]
    u = [(4,0,3),(0,4,3),(4,0,3)]
    assert menu(x,[v[:2] for v in u],[1]*3)[0] == 8
    assert menu(x,u,[1]*3)[0] == 10
    print('Alternating labels with review cost 1/4: 2/3 without review, 5/6 with review')
