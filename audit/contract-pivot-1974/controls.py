"""Exact interval-occurrence control, abstract sets only (not market enumeration)."""
from itertools import product
I=[(l,r) for l in range(4) for r in range(l,4)]+[(-1,-1)]
configs=valid=pivots=sharp=strict=0
for intervals in product(I,repeat=5):
    configs+=1
    A=[{i for i,(l,r) in enumerate(intervals) if l<=t<=r} for t in range(4)]
    if any(A[i]<=A[j] or A[j]<=A[i] for i in range(4) for j in range(i+1,4)):
        continue
    valid+=1
    U=set().union(*A)
    for b in range(4):
        w=[min(A[i]-A[i+1] if i<b else A[i+1]-A[i]) for i in range(3)]
        assert len(set(w))==3 and set(w)<=U-A[b]
        assert 3+len(A[b])<=len(U)
        pivots+=1
        sharp+=3+len(A[b])==len(U)
    strict+=max(map(len,A))>max(len(A[0]),len(A[-1]))
assert (configs,valid,pivots,sharp,strict)==(161051,1680,6720,4800,240)
print(configs,valid,pivots,sharp,strict)
