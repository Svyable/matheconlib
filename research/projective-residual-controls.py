# Exact multiplicative form of the log-spread controls. No floating-point.
from fractions import Fraction as Q
from itertools import product

def dot(A,v): return tuple(sum(a*b for a,b in zip(row,v)) for row in A)
def ratio(xs): return max(xs)/min(xs)
def divvec(a,b): return tuple(x/y for x,y in zip(a,b))
vectors=list(product(map(Q,range(1,4)),repeat=2))
n=0; rank=0
for a,b,c,d in product(map(Q,range(1,4)),repeat=4):
    A=((a,b),(c,d))
    for x,y in product(vectors,repeat=2):
        Ax,Ay=dot(A,x),dot(A,y)
        reward=divvec(y,Ay)  # log reward makes log(y) a fixed point
        Tx=tuple(r*t for r,t in zip(reward,Ax))
        D=ratio(divvec(x,y)); R=ratio(divvec(x,Tx)); T=ratio(divvec(Ax,Ay))
        # q=3 is admissible; k=1/2. Exponentiation gives rational powers.
        assert T**2<=D and D<=R**2 and R**2<=D**3
        n+=1
        if a*d==b*c:
            assert T==1 and D==R
            rank+=1
assert ratio(divvec((Q(1),Q(2)),(Q(1),Q(1))))==2
assert ratio(divvec((Q(1),Q(2)),(Q(1),Q(2))))==1
print("positive exact rational pairs:",n,"rank-one q=1:",rank,
      "identity counterexample residual ratio 1, error ratio 2")
