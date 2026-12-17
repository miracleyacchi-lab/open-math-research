from itertools import combinations
from sympy import cyclotomic_poly, symbols, Poly, divisors, mobius
from math import prod
X=symbols('x')
ps=[3,5,7,11,13]

def v2(n):
    return (n & -n).bit_length()-1

def v2_alt(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k

def eval_poly(coeff,x):
    v=0
    for c in reversed(coeff): v=v*x+c
    return v

# A: exact integer polynomial via Sympy; B: independent truncated Mobius
# product via geometric series and integer modular arithmetic.
count=descent=0
for k in (2,3,4):
    for rr in combinations(ps,k):
        r=prod(rr); p,q=rr[:2]
        coeff=list(map(int,reversed(Poly(cyclotomic_poly(2*r,X),X).all_coeffs())))
        assert coeff[0]==sum(coeff)==1
        d=q+1
        g=[1]+[0]*(d-1)
        for j in divisors(r):
            mu=int(mobius(r//j))
            if j>=d: continue
            if mu==1:
                g=[g[i]+(g[i-j] if i>=j else 0) for i in range(d)]
            elif mu==-1:
                for i in range(j,d): g[i]-=g[i-j]
        assert coeff[:d]==g
        if k%2==0: assert coeff[1]==1; peel=0; gap=1
        else:
            assert g[:p]==[(-1)**i for i in range(p)]
            assert g[p:q]==[0]*(q-p) and g[q]==1
            peel=(p-1)//2; gap=q-p+1
        count+=1
        for m in (4,8,12):
            x=2**m; R=eval_poly(coeff,x)
            # independent exact integer Mobius quotient
            num=prod(1+x**int(j) for j in divisors(r) if mobius(r//j)==1)
            den=prod(1+x**int(j) for j in divisors(r) if mobius(r//j)==-1)
            assert num%den==0 and num//den==R
            G=coeff[:]
            for _ in range(peel):
                assert G[:3]==[1,-1,1] and R%15==1
                assert v2(R-1)==v2_alt(R-1)==m
                z=1+(R-1)//2**(m-1)
                G=G[2:]; Rnew=(z+1)//2**(m+1)
                assert (z+1)==2**(m+1)*Rnew and Rnew==eval_poly(G,x)>1
                R=Rnew
            assert R%15==1 and G[gap]==1 and all(v==0 for v in G[1:gap])
            h=m*gap; assert v2(R-1)==v2_alt(R-1)==h
            z=1+(R-1)//2**(h-1)
            assert (z+1)%5!=0 and v2(z+1)==v2_alt(z+1)==2
            assert ((z+1)//4)%3==2
            descent+=1
print(f'PASS polynomial coefficient comparisons={count}; exact quotient/valuation descent comparisons={descent}')
# Check primorial-order proof constants independently of cyclotomic code.
assert len({pow(2,i,11) for i in range(1,11)})==10
for m in range(4,130,2):
    x=2**m
    if m%5==0:
        y=2**(m//5); d=y*y-y+1
        assert 1<d<x*x-x+1 and (x*x-x+1)%d==0
    else:
        assert any((1+2**v*(x-1))%11==0 and 1+2**v*(x-1)>11 for v in range(1,min(m,10)+1))
print('PASS 63 prime-support obstruction checks; regression only, not the general proof')
