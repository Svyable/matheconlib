"""Single-item interim feasibility under an explicitly supplied finite joint law."""
from collections import defaultdict, deque
from fractions import Fraction as Q


def _rational(x):
    if isinstance(x, float):
        raise ValueError("Use integers or rational strings")
    return Q(x)


def implement(joint, interim):
    """Return a conditional allocation on positive-mass profiles or a violated type cut.

    Profile keys are tuples of types. Interim keys are (bidder index, type).
    All positive-marginal types must be specified. Null types have no interim obligation.
    """
    p = {profile: _rational(mass) for profile, mass in joint.items()}
    if sum(p.values()) != 1 or min(p.values()) < 0:
        raise ValueError("Invalid joint law")
    n = len(next(iter(p)))
    if not n or any(len(profile) != n for profile in p):
        raise ValueError("Profile dimension mismatch")
    p = {t: m for t, m in p.items() if m}
    marginal = defaultdict(Q)
    for t, m in p.items():
        for i, a in enumerate(t):
            marginal[i, a] += m
    if set(interim) != set(marginal):
        raise ValueError("Provide one probability per positive-mass bidder type")
    x = {u: _rational(v) for u, v in interim.items()}
    if any(not 0 <= v <= 1 for v in x.values()):
        raise ValueError("Interim probabilities must be in [0,1]")
    demand = {u: marginal[u]*x[u] for u in x}
    total = sum(demand.values())
    source, sink = "source", "sink"
    residual = defaultdict(dict)

    def arc(u, v, capacity):
        residual[u][v], residual[v][u] = capacity, Q(0)

    for u, m in demand.items():
        arc(source, ("type", u), m)
    for t, m in p.items():
        arc(("profile", t), sink, m)
        for i, a in enumerate(t):
            arc(("type", (i, a)), ("profile", t), total + 1)

    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, cap in residual[u].items():
                if cap > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            break
        path, v = [], sink
        while v != source:
            path.append((parent[v], v))
            v = parent[v]
        increment = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= increment
            residual[v][u] += increment

    if any(residual[source].values()):
        cut = {u for u in x if ("type", u) in parent}
        left = sum(demand[u] for u in cut)
        right = sum(m for t, m in p.items() if any(u in cut for u in enumerate(t)))
        if left <= right:
            raise ArithmeticError("Cut verification failed")
        return {"cut": cut, "demand": left, "capacity": right}

    allocation = {t: tuple(residual["profile", t]["type", u]/m for u in enumerate(t))
                  for t, m in p.items()}
    if any(min(row) < 0 or sum(row) > 1 for row in allocation.values()):
        raise ArithmeticError("Ex post capacity verification failed")
    for (i, a), m in demand.items():
        if sum(p[t]*row[i] for t, row in allocation.items() if t[i] == a) != m:
            raise ArithmeticError("Interim verification failed")
    return {"allocation": allocation}
