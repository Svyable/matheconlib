from fractions import Fraction as Q
from math import lcm
P=[25,34,40,43,*range(45,56),57,61,68,79]
C=[Q(x) for x in '0 817/3267 1411/3861 122/297 953/2178 401/891 1052/2277 2203/4653 1151/2376 49/99 50/99 2599/5049 1349/2574 2797/5247 1448/2673 221/396 349/594 86594/133947 131146/166023 1'.split()]
D=lcm(*(x.denominator for x in C))
w={p:int(D*(b-a)) for p,a,b in zip(P,C,C[1:])}
assert len(w)==19 and min(w.values())>0 and sum(w.values())==D
print(D,w)
worst=max((Q((b-s)*sum(n for p,n in w.items() if not s<=p<=b),D),s,b) for s in range(101) for b in range(s,101))
assert worst[0]==Q(2450,99)
print(worst)

# Independent lower certificate. Consecutive marks force disjoint jumps.
marks=[0,25,38,42,44,45,46,47,48,49,50,51,52,53,54,55,57,61,71,99]
L=Q(2450,99)
for a,b in zip(marks,marks[1:]):
    upper = L/(99-a) if a else 0
    lower = 1-L/b if b<99 else 1
    assert lower>upper
assert len(marks)-1==len(P)
