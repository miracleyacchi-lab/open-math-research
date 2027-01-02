from math import gcd, lcm
from sympy import primerange, n_order
M=10080
present={3,5,7,13,31,61,103,127,487,823,991,1951,3967}
for sign,start in [(1,1),(-1,3)]:
    forbidden=[]
    for r in primerange(7,4097):
        if r in present and r not in (7,13,103):
            continue
        if M%(2*int(n_order(2,r)))==0:
            forbidden.append(r)
    candidates=[m for m in range(start,M,8) if gcd(m,M)==1]
    hits={}
    for m in candidates:
        for r in [5]+forbidden:
            x=pow(2,(m-1)//2,25 if r==5 else r)
            if (x*x+sign*x+3)%(25 if r==5 else r)==0:
                hits.setdefault(r,[]).append(m)
                break
    print(sign,len(candidates),len(candidates)-sum(map(len,hits.values())),{r:len(v) for r,v in sorted(hits.items())})
