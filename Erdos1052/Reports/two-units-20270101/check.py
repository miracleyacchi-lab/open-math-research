from sympy import factorint, divisors
from math import prod
from itertools import combinations
from fractions import Fraction
for b in range(1,46):
    Z=2**b+1
    for p,e in factorint(Z).items():
        if e!=1: continue
        if p%8==3:
            D=Z//p*((p+1)//4)
            if len(factorint(D))==1:
                print(b,p,factorint(D))
                assert p==3 or (b,p)==(5,11)
        if p%4==1:
            for q in set(factorint(Z//p))|set(factorint(p+1)):
                if q%4!=1 or p==q:continue
                num=Z*(p+1)*(q+1)
                den=4*p*q
                if num%den==0 and (num//den)%(p*q)!=0 and num//den%p and num//den%q:
                    assert len(factorint(num//den))!=1
for n in (6,60,90,87360,146361946186458562560000):
    F=factorint(n)
    O=[p**a for p,a in F.items() if p!=2]
    b=F[2]
    assert prod(Fraction(t+1,t) for t in O)==Fraction(2**(b+1),2**b+1)
    count=0
    for k in range(len(O)+1):
        for S in combinations(O,k):
            P=prod(S)
            V=prod(t+1 for t in S)
            J=(2**b+1)*V
            if J%P:continue
            A=J//P
            H=(A & -A).bit_length()-1
            assert A<2**(b+1) or k==len(O)
            L=[t for t in O if t not in S and A%t==0]
            assert A%prod(L)==0
            assert 2**H*prod(L)<=A
            count+=1
    print(n,count)
