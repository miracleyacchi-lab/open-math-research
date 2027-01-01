from sympy import factorint, n_order, isprime, divisors, primerange
from math import isqrt
s,E,r=3407,450894672,100198817
assert all(isprime(x) for x in (s,r,292979))
assert r+1==2*9*19*292979
assert (s-1)==2*13*131 and E==16*9*17*184189
print("order r",n_order(s,r))
D=divisors(E//16)
print("orders forced", [32*d for d in D])
L=[193,16762657,2100665535649,24247505338384261412931031390165249,658619809,590188897]
assert 2*193*16762657*2100665535649*24247505338384261412931031390165249==s**16+1
for q in L+[292979]:
    assert isprime(q)
    w=next((i for i in (1,2,3) if pow(q,s-1,s**(i+1))!=1),None)
    print(q, 'order from s',n_order(s,q),'order to s',n_order(q,s),'lift',w)
m=0
for q in primerange(5,10**6):
    if q%3==1 and pow(q,(s-1)//2,s)==s-1:
        m+=1
        assert pow(q,(s-1)//2,s**3)!=s**3-1
print('small candidates',m)
print('4(E-1)',4*(E-1))
print('2sqrt(E) floor',isqrt(4*E))
