"""Small independent checks with integer arithmetic, including inclusive endpoints."""
from itertools import combinations_with_replacement, product

def worst(k, prices):
    return max((b-s)*sum(not s <= p <= b for p in prices)
               for s in range(k+2) for b in range(s,k+2))

count = 0
for k in range(1,9):
    value = (k//2)*((k+1)//2)
    assert worst(k, range(1,k+1)) == value
    for n in range(1,6):
        for prices in combinations_with_replacement(range(k+2), n):
            assert k*worst(k, prices) >= n*value
            count += 1
print("lotteries checked:", count)

checks = tight = 0
for D in range(1,10):
    for p,q in product(range(D+1),repeat=2):
        for a,b,c,d in product(range(4),repeat=4):
            def V(z):
                return max(a*z+b*(2*D-z), c*z+d*(2*D-z))
            loss = V(2*p)+V(2*q)-2*V(p+q)
            assert 0 <= loss <= 6*abs(p-q)
            tight += int(loss == 6*abs(p-q) and loss > 0)
            checks += 1
print("binary pools checked:",checks,"positive tight cases:",tight)
