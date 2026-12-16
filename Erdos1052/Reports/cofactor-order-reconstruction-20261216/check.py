from math import prod
from sympy import factorint, n_order

def valuation(n,b):
    h=0
    while n%b==0:
        n//=b;h+=1
    return h

count=full=deficient=0
for b in [2,3,5,7]:
    for E in range(3,22):
        Q=b**E+1
        for p in map(int,factorint(Q)):
            if p==2: continue
            M=Q//p
            if M<=2: continue
            h=valuation(p+1,b)
            if h>=E: continue
            assert (M+1)%b**h==0
            d=(M+1)//b**h
            assert d>0
            order=int(n_order(b,M))
            assert order%2==0
            g=order//2
            assert E%g==0 and (E//g)%2==1 and (b**g+1)%M==0
            count+=1
            if g==E: full+=1
            else:
                deficient+=1
                r=E//g
                assert M==b**g+1 and len(factorint(r))==1 and list(factorint(r).values())==[1]
                odd=E//2**valuation(E,2)
                assert len(factorint(odd))==1 and r in factorint(odd)
                if b%2: assert h==0 and d==b**g+2
            if b==5:
                assert d%4==3
                if h:
                    j,s=divmod(E,h)
                    assert (d**j+5**s)%M==0 and 2*d**j>=d*5**h
                for q in map(int,factorint(Q)):
                    if q in (2,p) or q> M or factorint(Q)[q]!=1:continue
                    hq=valuation(q+1,5)
                    dq=(Q//q+1)//5**hq
                    assert (Q//q+1)%5**hq==0
                    assert dq*(d*5**h)**2>5**E
print('cofactor order controls:',count,'full:',full,'deficient:',deficient)
# Fifth UPN, with source trees {13,7}, {37,19}, {109,11,3}, {313,157,79}.
for b,E,trees in [(2,18,[[13,7],[37,19],[109,11,3]]),(5,4,[[313,157,79]])]:
    Q=b**E+1
    direct=Q//prod(t[0] for t in trees)
    for t in trees:
        p=t[0];h=valuation(p+1,b);d=(Q//p+1)//b**h
        outside=[q for other in trees if other is not t for q in other]
        smooth=prod(2**valuation(q+1,2)*5**valuation(q+1,5) for q in outside)
        assert direct*smooth<2*(d*b**h)
        if b==5: assert 2*smooth<2*(d*b**h)
print('known fifth UPN complement controls: PASS')
# Singleton five-source packet: no new root can supply a reserved label.
for G,qs,expected in [(1,[3],[(3,3,[2])]),(2,[13,7],[(13,13,[12]),(7,3,[0])]),(4,[313,157,79],[(313,313,[312]),(157,39,[0]),(79,39,[10])])]:
    x=5**G
    found=[]
    for q in qs:
        if (x+1)%q==0:
            found.append((q,q,[q-1]))
        else:
            L=int(n_order(x,q))
            found.append((q,L,[r for r in range(L) if (pow(x,r,q)+x+2)%q==0]))
    assert found==expected
print('reserved-root congruence controls: PASS')
