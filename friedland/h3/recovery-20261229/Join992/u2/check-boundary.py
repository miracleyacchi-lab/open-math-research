"""Finite cross-check at d=32,33,34. Each filter checks a necessary arithmetic condition.
We do not decide all predicates in RootPortSecond198."""
from math import gcd
from fractions import Fraction
from collections import Counter
def ceilings(a,b,d):
    L=a+b-2
    e=L+d
    r=a*b-e
    c=r*L//e
    assert 4<=a<=b<c<(a-1)*(b-1)
    assert (a*b*c+c+L-1)//(L+c)==r
    return e,r,c
def gate(a,b,d):
    e,r,c=ceilings(a,b,d)
    m,s=divmod(e,d)
    t=d-s
    if not min(s,t)>=a-2:return 0
    if gcd(e,d)>1:return 1
    k,z=divmod(s-1,t)
    if k+(t+z)<=m and z+1<=a-3 and (k+2)*m+k+1<=b:return 2
    if (d-s-1)%s==0 and ((d-s-1)//s+2)*m+1<=b:return 3
    # If P/Q pays, Q >= ceil(P*d/e) and P <= b. It suffices to
    # search Q <= ceil(b*d/e) <= d, with maximal P for each Q.
    h=r-c
    for Q in range(1,d+1):
        P=min(b,Q*e//d)
        if Q*r<=P*h:return 4
    if e%a==0 or e%b==0:return 5
    return 6
def run():
    results={}
    for d in (32,33,34):
        outcomes=Counter()
        classes={5:[],6:[]}
        for a in range(5,(d+3)//2+1):
            u=a*(a-2+d)*d-(a-2+d)
            for b in range(25000,u):
                stage=gate(a,b,d)
                outcomes[stage]+=1
                if stage in classes:
                    e,r,c=ceilings(a,b,d)
                    classes[stage].append((a,b,c,r,e,d,r-c))
        print('d',d,'first rejection (0-5) or retained (6)',[outcomes[k] for k in range(7)])
        print('last two categories',classes)
        results[d]=classes
    assert results[32][5]==[(17,25504,407506,408017,25551,32,511)]
    assert results[32][6]==results[33][6]==[]
    assert any(row[0:2]==(17,28254) for row in results[34][6])
    # Independently compare all possible widths at the first retained size.
    a,b,d=17,28254,34
    e,r,c=ceilings(a,b,d)
    assert not any(((p*d+e-1)//e)*r<=p*(r-c) for p in range(1,b+1))
    assert Fraction(e,d)-Fraction(r,r-c)==Fraction(19,d*(r-c))
    print('At (17,28254), all integer widths 1..28254 checked.')
    print('Retained cases are NOT verified counterexamples or a census of the original scope.')
if __name__=='__main__':run()
