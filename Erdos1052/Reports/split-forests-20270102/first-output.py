from math import lcm
from sympy import n_order
patterns = [(5,1,1,40,2),(5,1,17,40,1),(5,1,33,40,4),
            (5,-1,3,40,2),(5,-1,11,40,1),(1,-1,1,8,9),(1,1,3,8,2)]
def numerator(m,s,c,r):
    return (pow(2,m-1,r)+s*pow(2,(m-1)//2,r)+c)%r
def constants(G,length):
    return [3,8,48,128][:length] if G==5 else [2**i for i in range(length)]
small = [7,13,103,31,61,127,3967,487,823,991,1951]
for r in small:
    for G,s,a,M,length in patterns:
        period=lcm(M,2*int(n_order(2,r)))
        for i,c in enumerate(constants(G,length),1):
            for m in range(a,period,M):
                if numerator(m,s,c,r): continue
                reason='open'
                if r in (7,13,103):
                    reason='used'
                elif period%3==0 and m%3==0:
                    reason='3 divides m'
                else:
                    for q in (7,11,13,29,103):
                        if period%(2*int(n_order(2,q))): continue
                        for j,v in enumerate(constants(G,i),1):
                            if not numerator(m,s,v,q):
                                reason=f'output {j} divisible by {q}'
                if r in (31,61,127,3967):
                    assert reason!='open'
                if reason=="open" and G==5 and s==1:
                    assert (i,r,m,period) in [(1,991,2201,3960),(1,1951,4097,7800)]
                if r not in (7,13,103):
                    print(G,s,i,r,m,period,reason)

from sympy import primerange
small_product = 487*823*991*1951
assert small_product < 2**40
for m in primerange(29,53):
    x=2**((m-1)//2)
    for G,sign,a,M,length in patterns:
        if m%M != a: continue
        for i,c in enumerate(constants(G,length)):
            den = 2**i if G==1 else [5,40,80,640][i]
            num = x*x+sign*x+c
            assert num%den==0
            assert small_product%(num//den)!=0
print("Small m checks passed")

for m,r,M in [(2201,991,3960),(4097,1951,7800)]:
    assert m%M==m and m< M and M%40==0
    x=2**((m-1)//2)
    assert (x*x+x+3)%(5*r)==0
    q=(x*x+x+3)//(5*r)
    if r==1951:
        assert q%5==4
    else:
        for b in [1,1,5,1,4]:
            assert (q+1)%2**(b+1)==2**b
            q=(q+1)>>b
        assert q%3==2
print("Two small side factors checked")
