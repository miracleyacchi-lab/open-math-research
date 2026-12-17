from math import gcd, lcm
from itertools import combinations

# Exact four-block sign split and square-lift under weaker sum-divisibility assumptions.
def v2(n): return (n & -n).bit_length()-1
pairs = [(x,X) for x,X in combinations(range(1,102,2),2) if gcd(x,X)==1]
count=0; equal_v2=0; sum_balanced=0; lift_checks=0; crystal_hits=0; max_H=0; examples=[]
for x,X in pairs:
    A,B=(x+X)//2,(X-x)//2
    for y,Y in pairs:
        if gcd(x*X,y*Y)!=1 or x*y<=1: continue
        a,b,c,d=x*y,X*Y,x*Y,X*y
        S,U=a+b,c+d
        G=gcd(S,U)
        g1,g2=gcd(B,(Y+y)//2),gcd(A,(Y-y)//2)
        assert gcd(g1,g2)==1
        if v2(S)==v2(U):
            assert G==2*g1*g2
            equal_v2+=1
        else:
            assert G==4*g1*g2
        count+=1
        N=a*b+1
        if N%S or N%U: continue
        k,l=N//S,N//U
        if not (k%2 and l%2): continue
        sum_balanced+=1
        H=gcd(k+1,l+1)//2
        M=gcd((a+1)*(b+1),(c+1)*(d+1))
        assert M==2*G*H
        if G%(2*H): continue
        r=G//(2*H)
        h1,h2=gcd(H,g1),gcd(H,g2)
        assert h1*h2==H
        r1,r2=g1//h1,g2//h2
        assert r1*r2==r
        M=gcd((a+1)*(b+1),(c+1)*(d+1))
        assert M==2*G*H==4*H*H*r
        assert (X-x)%(2*h1*h1*r1)==0
        assert (Y-y)%(2*h2*h2*r2)==0
        C=(X-x)//(2*h1*h1*r1); E=(Y-y)//(2*h2*h2*r2)
        assert C*E==(S-U)//M
        lift_checks+=1
        max_H=max(max_H,H)
        if len(examples)<5: examples.append((x,X,y,Y,G,H,r,C,E))
        if S%(k+1)==0 and U%(l+1)==0:
            crystal_hits+=1
print(dict(four_block_cases=count,equal_v2=equal_v2,weaker_balanced_cases=sum_balanced,lift_checks=lift_checks,max_H=max_H,crystal_hits=crystal_hits,examples=examples),flush=True)

# Exact determinant factorization on arbitrary balanced quotient data (not crystal witnesses).
count=0; nontrivial=0
for k in range(3,402,2):
    for l in range(k+2,502,2):
        v=k*(k+1); u=l*(l+1); g=gcd(u,v)
        P,Q=u//g,v//g
        for d in (1,2,3,4,7):
            p,q=d*P,d*Q
            if q<4: continue
            S,U=p*(k+1),q*(l+1)
            G=gcd(S,U); D=gcd(k,l); H=gcd(k+1,l+1)//2
            assert G%(2*H)==0
            r=G//(2*H)
            assert r%d==0 and lcm(p,q)%r==0
            M=2*G*H
            J=G*G-p*q*D*D
            assert J>0 and J%(d*r)==0
            J0=J//(d*r)
            assert (S-U)%M==0
            C=(S-U)//M
            assert C*J0==(p-q)//d
            count+=1
            nontrivial+=int(C>1 and J0>1)
print(dict(balance_cases=count,nontrivial_defect_cases=nontrivial,status='PASS'),flush=True)
