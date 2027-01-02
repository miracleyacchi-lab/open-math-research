from sympy import factorint, n_order, isprime
from math import gcd

single = [2**j for j in range(9)]
five = [3,8,48,128]
for c in sorted(set(single+five)):
    R = 4*c*c+4*c+5
    for q in factorint(R):
        if q <= 4096:
            continue
        t = int(n_order(2,q))
        print("opposite top",c,q,t)
        assert t%4 or not isprime(t//4) or (t//4)%8 not in (1,3)
for c in single:
    for d in five:
        R = (c-d)**2+2*(c+d)
        for q in factorint(R):
            if q <= 4096:
                continue
            print("opposite first outputs",c,d,q)
            assert (c,d,q) == (128,3,15887)
            assert pow((c-d)*pow(2,-1,int(q)),int(n_order(2,q)),int(q)) == q-1
for m in range(29,250,2):
    h=(m+1)//2
    x=1<<(h-1)
    for sign in [-1,1]:
        B=x+sign
        for G in range(1,100,2):
            g=gcd(B,G)
            D=G//g
            for S in range(0,h-1,5):
                p=(B*2**(h-S))//G+1
                if p%2==0:
                    continue
                b=((p+1)&-(p+1)).bit_length()-1
                if S+b>=h:
                    continue
                V=(p+1)>>b
                for u in [V]+[j for j in range(3,50,2) if V%j==0]:
                    next_D=G*u//gcd(B,G*u)
                    assert next_D%D==0 and next_D>=u*2**(b-1)
                    if V//u<=u:
                        assert 2**(h-S)<2*next_D**3
print("All checks passed")
