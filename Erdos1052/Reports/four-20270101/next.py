from first import *
from math import gcd
U=max(w-F(1,3**(5 if sum(v3(q+1) for q in s)<=7 else 11))+F(1,3**97) for w,s,u in base)
def order(p,q):
    return next((j for j in range(1,p) if pow(q,j,p)==p-1),None)
for p in (43,131,197,263,593,2371,3557):
    print(p,order(p,2),order(p,3))
    if p==593:
        def feasible(r):
            v=odd(r+1)//p
            if v%p==0 or not valid(r):return False
            return not any(v%q==0 for q in (5,7,11))
        best=[]
        for r in range(2*p-1,20001,2*p):
            if prime(r) and feasible(r) and U+loghi(p)+cap(r)>=L:best.append(r)
        print('593 ordinary successors',best)
        assert U+loghi(p)+F(2,20000)<L
