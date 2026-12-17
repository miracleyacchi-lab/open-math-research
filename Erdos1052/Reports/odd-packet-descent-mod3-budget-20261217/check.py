from math import prod, isqrt

def v(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def alt(x, t):
    return sum((-1)**i * x**i for i in range(t))

primes = [q for q in range(3, 80, 2) if all(q%d for d in range(2,isqrt(q)+1))]
A = B = C = 0
for m in range(1,52,2):
    x=2**m
    for t in range(3,152,2):
        Q=(x**t+1)//(x+1)
        assert Q==alt(x,t)
        assert (Q-1)&-(Q-1)==x and v(Q-1,2)==m
        z=Q-1+x
        assert z&-z==x*x and v(z,2)==2*m
        assert v(1+(Q-1)//2**(m-1)+1,2)==m+1
        if t%4==1:
            assert Q%5==1
            for j in range(m):
                p=1+(Q-1)//2**j
                assert p%5==1
                assert v(p+1,2)==(1 if j<m-1 else m+1)
        if m==1:
            assert Q+1==4*(2**(t-2)+1)//3 and (Q+1)%5!=0
        A+=1
for b in [2,5,11,17,23,29]:
    for d0 in range(1,40,2):
        x=b**d0
        for t in [5,11,17,23,29]:
            Q=(x**t+1)//(x+1)
            assert Q*(x+1)==x**t+1 and Q%3==2 and Q%2==1
            for q in primes:
                direct=Q%q
                polynomial=alt(x%q,t)%q
                assert direct==polynomial
                if q!=t and q%3==2 and direct==0:
                    assert (x+1)%q!=0 and (x**t+1)%q==0
                B+=1
for b in [2,5,11,17]:
    for t in [5,11,17]:
        for u in [5,11,17]:
            ds=[3*t*u,3*u,3]
            roots=[b**d+1 for d in ds]
            Qs=[roots[i]//roots[i+1] for i in range(2)]
            assert prod(Qs)*roots[-1]==roots[0]
            for q in primes:
                if q in [t,u]: continue
                hits=[i for i,Q in enumerate(Qs) if Q%q==0]
                assert len(hits)<=1
                if hits: assert roots[-1]%q!=0
                C+=1
print('binary packet identity/valuation cases:',A)
print('independent quotient polynomial/residue checks:',B)
print('nested quotient distinct-loss checks:',C)
print('PASS (arithmetic regressions, not UPN solutions)')
