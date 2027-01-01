from sympy import primerange, factorint
for x in [100,1000,10000,100000]:
    L=[]
    for p in primerange(3,x+1):
        q=max(factorint(p*p+1))
        if q>p:
            assert (p*p+1)%(q*q)
            L.append((q,p))
    print(x,len(L),max(L))
