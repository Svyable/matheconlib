"""Small exact joint-design games. Python 3.10+, standard library only.
Input: python solve.py [case.json]. Use integers or rational strings. This is
exhaustive enumeration for small cases. All indices and priority edges are 0-based.
"""
from fractions import Fraction as R
from itertools import combinations, product
import json, sys


def rational(x):
    if type(x) not in (int, str):
        raise ValueError("Supply integers or fraction strings")
    return R(x)


def solve_linear(a):
    """Unique solution of a square augmented system, or None."""
    n = len(a)
    for i in range(n):
        k = next((j for j in range(i,n) if a[j][i]), None)
        if k is None:
            return
        a[i],a[k] = a[k],a[i]
        a[i] = [v/a[i][i] for v in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [v-a[j][i]*u for v,u in zip(a[j],a[i])]
    return [row[-1] for row in a]


def dot(a,b):
    return sum((s*t for s,t in zip(a,b,strict=True)),R(0))


def player(matrix):
    """Enumerate vertices of the row player's epigraph."""
    n,m = len(matrix),len(matrix[0])
    best = None
    for k in range(1,min(n,m)+1):
        for rows in combinations(range(n),k):
            for cols in combinations(range(m),k):
                z = solve_linear([[matrix[i][j] for i in rows]+[R(-1),R(0)] for j in cols]
                                 + [[R(1)]*k + [R(0),R(1)]])
                if z is None or min(z[:-1])<=0 or (best and z[-1]>=best[0]):
                    continue
                q = [R(0)]*n
                for i,s in zip(rows,z[:-1]):
                    q[i] = s
                if max(dot(q,c) for c in zip(*matrix)) <= z[-1]:
                    best = z[-1],q
    if best is None:
        raise ArithmeticError("No certified optimum")
    return best


def saddle(matrix):
    v,q = player(matrix)
    w,r = player([[-t for t in c] for c in zip(*matrix)])
    if not (v == -w and sum(q)==sum(r)==1 and min(q+r)>=0 and
            max(dot(q,c) for c in zip(*matrix)) == v == min(dot(row,r) for row in matrix)):
        raise ArithmeticError("Primal/dual check failed")
    return v,q,r


def analyze(data):
    mu = list(map(rational,data["probabilities"]))
    stakes = [list(map(rational,row)) for row in data["stakes"]]
    ideal,edges = data["ideal"],data["priority_edges"]
    n,l = len(mu),len(stakes)
    if not n or not l or min(mu)<0 or sum(mu)!=1 or len(ideal)!=l:
        raise ValueError("Invalid probabilities or number of layers")
    if any(len(w)!=n or min(w)<0 or len(a)!=n or not set(a)<={0,1} for w,a in zip(stakes,ideal)):
        raise ValueError("Supply nonnegative stakes and binary actions")
    if any(i not in range(l) or j not in range(l) for i,j in edges):
        raise ValueError("Unknown priority")
    sets = [s for k in range(1,l+1) for s in combinations(range(l),k)
            if all(j not in s or i in s for i,j in edges)]
    plans, seen = [],set()
    for bundle in data["bundles"]:
        scores = [list(map(rational,row)) for row in bundle["scores"]]
        c = rational(bundle["cost"])
        if len(scores)!=n or len(set(map(len,scores)))!=1:
            raise ValueError("Scores must have one row per state with equal row lengths")
        levels = [sorted(set(col))+[max(col)+1] for col in zip(*scores)]
        for t in product(*levels):
            gate = tuple(all(a<=b for a,b in zip(t,row)) for row in scores)
            for d in product([0,1],repeat=2):
                policy = tuple(d[g] for g in gate)
                key = (bundle["name"],c,policy)
                if key in seen:
                    continue
                seen.add(key)
                loss = [c+sum(mu[i]*w[i] for i in range(n) if a[i]!=policy[i])
                        for a,w in zip(ideal,stakes)]
                plans.append(dict(bundle=key[0],threshold=t,decoder=d,policy=policy,loss=loss))
    if not plans:
        raise ValueError("Need at least one bundle")
    matrix = [[sum(p["loss"][i] for i in s)/len(s) for s in sets] for p in plans]
    base = [min(c) for c in zip(*matrix)]
    rivals = [c.index(min(c)) for c in zip(*matrix)]
    out = dict(plans=plans,lower_sets=sets,flat_loss_matrix=matrix,optimal_rivals=rivals)
    for name,baseline in [("loss",[R(0)]*len(sets)),("regret",base)]:
        game = [[v-b for v,b in zip(row,baseline)] for row in matrix]
        v,q,r = saddle(game)
        p = [sum((a/len(s) for s,a in zip(sets,r) if i in s),R(0)) for i in range(l)]
        assert all(p[i]>=p[j] for i,j in edges)
        assert sum(p)==1
        credit = dot(r,baseline)
        assert min(dot(h["loss"],p) for h in plans) == v+credit
        out[name] = dict(value=v,lottery=q,nature=r,layer_marginal=p,benchmark_credit=credit,
                         best_pure=min(map(max,game)),lower_bounds=[dot(row,r) for row in game],
                         upper_tests=[dot(q,col) for col in zip(*game)])
    return out


if __name__ == "__main__":
    from pathlib import Path
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("sensors.json")
    print(json.dumps(analyze(json.loads(path.read_text())),indent=2,default=str))
