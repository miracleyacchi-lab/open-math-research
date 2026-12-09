"""Exact finite arithmetic closure for the odd-axis theorem.
Search provides schedules; audit checks all actual hypotheses independently.
No tangent rank computation or assumption of transversality in this file.
"""
from scan import verify, flexible
from itertools import product
from fractions import Fraction

def R(a,m):
    D=a+2*m-2
    return (a*m*m+D-1)//D

def anchors(a):
    # By the proved ceiling identity, no new anchor after M+1.
    M=(a*(a-2)**2-(a-2))//2
    return [m for m in range(a,M+2) if m<a+2 or R(a,m)<R(a,m-2)+a]

def rank_locus_bound(k,u,G,h):
    # Independent enumeration including every feasible residual rank.
    D=[]
    for c in range(min(k,h)+1):
        if G==1 and c:continue
        n=k-c
        head=(2*G-1)*c+2*c*u
        for x,y in product(range(min(n,u)+1), repeat=2):
            for z in range(min(u-x,u-y)+1):
                if c+x+y+z<=h:
                    D.append(head + x*(n+u-x)+y*(n+u-y)
                        +u*u-(u-y)*(u-x)+z*(2*u-x-y-z))
    return max(D)

# Cache independently checked rank bounds.
from functools import lru_cache
rank_locus_bound=lru_cache(None)(rank_locus_bound)

def audit(a,m,path,fixed):
    r=R(a,m);L=2*m-2;v=m*m-r;sigma=r*L-a*v;eps=v%2
    assert 0<=sigma<a+L and sigma%2==eps
    assert len(path)==(a-1)//2
    prevN=0;prevG=1;prevB=0;prevS=0;prevc=0;N=0
    for i,line in enumerate(path):
        if fixed:
            ii,k,S,B,G,P,gs=line;c=sigma if i==len(path)-1 else eps
        else:ii,k,c,S,B,G,P,gs=line
        d=3 if i==0 else 2;N+=k
        assert ii==i and P==prevG and B==sum(gs) and G==max(gs,default=1)
        assert all(2<=g<=6 for g in gs)
        assert sum(g*(g-1) for g in gs)==S and S%2==0 and 0<=S<=L
        assert eps<=c<=sigma and c%2==eps and c>=prevc
        assert (3+2*i)*v-N*L+c==S
        assert prevB<=k and r-B>=k
        assert d*v-k*L+prevS==S+prevc-c
        r0=r-B
        if i==0: assert m<=k and 2*k<=3*m-2
        else:
            u=m-k;E=r0-k
            assert 2<=k<m and E>=(u+prevG)**2-prevG
        if S:
            h=2*G if i==0 else 2*G-2
            assert 1<=h<m
            if i==0:
                assert r0>=3*m+2
                D=max(h*(2*m-h)+4,h*(2*m-2-h)+2*m-2)
                assert (r0>=h*(2*m-h) or 2*(r0-m)>=D or
                        r0>=4*m-4 and 3*(r0-m)>=D)
            else:
                assert (r0>=h*(2*m-h) or E>=rank_locus_bound(k,u,prevG,h))
        prevN=N;prevG=G;prevB=B;prevS=S;prevc=c
    assert N==r and prevS==prevB==0 and prevc==sigma

EXPECTED={(15,15),(15,17),(15,26),(17,18),(17,35),(19,23),
          (21,23),(21,26),(23,23),(23,24),(23,26)}

def search_audit(a,m):
    path=verify(a,m,detail=True)
    fixed=path is not None
    if not fixed:path=flexible(a,m,details=True)
    if path is None:return 0,None
    audit(a,m,path,fixed)
    return len(path),'fixed' if fixed else 'flexible'

if __name__=='__main__':
    n=0;covered=0;blocks=0;exceptions=set()
    for a in range(15,26,2):
        aa=anchors(a);n+=len(aa);f=x=0;bad=[]
        for m in aa:
            b,kind=search_audit(a,m)
            if kind is None:exceptions.add((a,m));bad.append(m)
            else:covered+=1;blocks+=b;f+=kind=='fixed';x+=kind=='flexible'
        print('ANCHORS',a,len(aa),'fixed',f,'flexible',x,'literal',bad,flush=True)
    assert (n,covered,exceptions)==(327,316,EXPECTED)
    print('ANCHOR_TOTAL',n,'arithmetic',covered,'literal',len(exceptions),'block_profiles',blocks,flush=True)
    n=blocks=0;flex=0
    # Uniform estimates treat a>=27,m>=2a, and a>=39,a<=m<=2a.
    for a in range(27,39,2):
        for m in range(a,2*a):
            b,kind=search_audit(a,m);assert b,(a,m)
            n+=1;blocks+=b;flex+=kind=='flexible'
        print('NEAR_SQUARE_PASS',a,a,2*a-1,flush=True)
    assert n==192
    print('NEAR_TOTAL',n,'block_profiles',blocks,'flexible',flex,flush=True)
    # Exact endpoint checks of the polynomial inequalities in the paper.
    # The polynomial expressions are expanded in a-A with positive coefficients.
    for a in (27,39):
        if a==27:
            assert Fraction(4,5)*a*a-Fraction(125,6)*a+Fraction(1,2)>0
            assert Fraction(11,20)*a*a-Fraction(41,6)*a-Fraction(45,4)>0
        else:
            assert Fraction(13,75)*a*a-Fraction(299,50)*a-Fraction(759,25)>0
            assert Fraction(1,3)*a*a-Fraction(141,10)*a+48>0
    print('FINITE_ARITHMETIC_PASS',flush=True)
