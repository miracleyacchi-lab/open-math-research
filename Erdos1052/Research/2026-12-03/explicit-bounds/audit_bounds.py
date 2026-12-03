"""Exact checks of the general arithmetic inequalities (not a proof by testing)."""
from fractions import Fraction as Q
from math import prod,isqrt
import json

def vp(n,p):
    h=0
    while n%p==0:n//=p;h+=1
    return h

def log_floor_ratio(n,d,b):
    assert n>=d>0
    c=0
    while n>=b*d:d*=b;c+=1
    return c

def E(X):
    Y=(5**X).bit_length()-1
    s=X
    for j in range(Y):s=2*s+log_floor_ratio(2**Y*(Y-j+1),5**X,5)
    assert s<=5**X*(X+log_floor_ratio(3*X,1,5))
    return Y,s

def packet_gap(d,q,T):
    C=(2**(d*q)+1)//(2**d+1)
    N=d*(q-1)
    # unique H with 1 < F < 2, if present (C is not smooth in actual packets)
    h=max(0,C.bit_length()-(5**T).bit_length())
    while 2**h*5**T<=C:h+=1
    if h>0 and 2**h*5**T>=2*C:
        h-=1
    F=Q(2**h*5**T,C)
    if not (1<F<2):return None
    k=N-h
    assert k>=1 and 2**k<2*5**T
    x=Q(1,2**d); y=Q(5**T,2**k)
    assert F==y*(1+x)/(1+x**q)
    if 2**d>=4*5**T:
        assert y>1 and F-1>Q(1,2*5**T)
        branch=0
    elif 2**(d*q)>=16*25**T:
        A=y*(1+x)
        assert A>1 and A-1>Q(1,8*25**T)
        branch=1
    else:
        assert C<16*25**T and F-1>=Q(1,C)
        branch=2
    assert F-1>Q(1,32*25**T)
    return branch

def factors(n):
    out=[];d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return out

def forest(e):
    todo=[p for p in factors(5**e+1) if p not in (2,5)];S=set()
    while todo:
        p=todo.pop()
        if p in S:continue
        S.add(p);todo.extend(q for q in factors(p+1) if q not in (2,5))
    return sorted(S)

def check_actual(a,e,P):
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    S=forest(e);Y=sum(vp(p+1,2) for p in S);X=e-sum(vp(p+1,5) for p in S)
    assert Y==(5**X).bit_length()-1
    R=Q(2**(Y+1),5**X);F=Q(1);H=T=0;roots=[]
    for j,p in enumerate(S):
        D=prod(roots); assert F==Q(2**H*5**T,D)
        assert R-F>=F/Q(5**(X+T))
        assert p<R*(len(S)-j+1)/(R-F)
        old=X+T
        t=vp(p+1,5); h=vp(p+1,2)
        c=log_floor_ratio(2**Y*(len(S)-j+1),5**X,5)
        assert old+t<=2*old+c
        children=[q for q in factors(p+1) if q not in (2,5)]
        assert all(q in roots for q in children)
        roots=[q for q in roots if q not in children]+[p]
        F*=Q(p+1,p);H+=h;T+=t
    assert 2*prod(roots)==5**e+1 and X+T==e
    assert e<=E(X)[1]
    return dict(a=a,e=e,X=X,Y=Y,vertices=len(S),E=E(X)[1])

if __name__=='__main__':
    qs=[q for q in range(3,102,2) if all(q%d for d in range(3,isqrt(q)+1,2))]
    cnt=[0,0,0];skip=0
    for d in range(1,41):
        for q in qs:
            for T in range(1,25):
                branch=packet_gap(d,q,T)
                if branch is None:skip+=1
                else:cnt[branch]+=1
    # only exact (a,e,P) controls, not guessed positive solutions
    known=[check_actual(2,1,[3]),check_actual(6,1,[3,7,13]),check_actual(18,4,[3,7,11,13,19,37,79,109,157,313])]
    table=[dict(X=x,Y=E(x)[0],E=E(x)[1]) for x in range(1,101)]
    print(json.dumps(dict(gap_cases=sum(cnt),gap_branches=cnt,nonadmissible_cases=skip,recurrence_cases=len(table),bounds=table[:10],known=known),indent=2))
