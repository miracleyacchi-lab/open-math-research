"""Exact arithmetic regressions. No claim that synthetic rows form UPNs."""
from math import gcd, prod
from random import Random


def val(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k,n


def check(rows,b,q,K,L,raw=None):
    # rows=(label, own, foreign, children); children are distinct frontier labels.
    H=W=0;front=set();R=1;M=1;states=[(H,W,R,M,q**K-b**L,front.copy())]
    creation={};windows=0;last=0;raw_states=[]
    if raw:
        A,D=raw;raw_states=[A-D]
    for idx,(p,h,w,children) in enumerate(rows,1):
        children=set(children);J=prod(children)
        assert children<=front and p>last and gcd(p,b*q)==1
        m=b**h*q**w;assert m>=2 and p==m*J-1
        U=R//J;assert R%J==0
        before=states[-1][4];H+=h;W+=w;assert W<=K
        front=(front-children)|{p};R=prod(front);M*=m
        z=q**(K-W)*R-b**(L+H)
        assert z==b**h*before-q**(K-W)*U
        states.append((H,W,R,M,z,front.copy()))
        if raw:
            d=A*R-D*M
            assert d==m*raw_states[-1]-A*U
            raw_states.append(d)
        if len(children)==1:
            c=next(iter(children));i=creation[c];j=idx
            if j>i+1:
                assert c in states[i][5] and c in states[j-1][5]
                h0,w0,r0,m0,d0,_=states[i-1];h1,w1,r1,m1,d1,_=states[i]
                h2,w2,r2,m2,d2,_=states[j-1];h3,w3,r3,m3,d3,_=states[j]
                mu=b**(h1-h0);nu=b**(h3-h2);P=b**(h2-h1);Q=q**(w2-w1);ell=q**(w3-w2);C=b**(L+h1)
                BB=mu*d0-d1;BBp=nu*d2-d3
                assert BB==q**(K-w1)*(r1//c) and BBp==q**(K-w3)*(r2//c)
                assert P*Q>=2
                assert ell*BBp*(C+d1)==BB*(P*C+d2)
                assert C*(ell*BBp-P*BB)==d2*BB-d1*ell*BBp
                if raw:
                    e0,e1,e2,e3=[raw_states[k] for k in (i-1,i,j-1,j)]
                    mu=m1//m0;nu=m3//m2;P=m2//m1;C=D*m1
                    BB=mu*e0-e1;BBp=nu*e2-e3
                    assert BB==A*(r1//c) and BBp==A*(r2//c)
                    assert C*(BBp-P*BB)==e2*BB-e1*BBp
                windows+=1
        creation[p]=idx;last=p
    return states,windows


def synthetic(rng,b,q):
    # Begin with a leaf, retain it while arbitrary rows are added,
    # then add its unary parent. Rows can be composite; algebra only.
    front=set();rows=[];last=0
    def add(children,zero_own=False):
        nonlocal last,front
        J=prod(children)
        for _ in range(5000):
            h=0 if zero_own else rng.randrange(0,8)
            w=rng.randrange(0,12)
            m=b**h*q**w;p=m*J-1
            if m>=2 and p>last and gcd(p,b*q)==1 and p%2:
                rows.append((p,h,w,tuple(children)));front=(front-set(children))|{p};last=p;return p
        # Guaranteed fallback: m divisible by 2,b,q and large enough.
        h=w=1
        while b**h*q**w*J-1<=last:h+=1
        p=b**h*q**w*J-1;rows.append((p,h,w,tuple(children)));front=(front-set(children))|{p};last=p;return p
    anchor=add([])
    for _ in range(rng.randrange(1,7)):
        other=list(front-{anchor});rng.shuffle(other)
        add(other[:rng.randrange(len(other)+1)],zero_own=(b==5 and rng.randrange(3)==0))
    add([anchor]);return rows


def known():
    # Fifth known UPN, a=18,e=4, X=3,Y=6,c=1.
    binary=[(3,2,0,()),(7,3,0,()),(11,2,0,(3,)),(13,1,0,(7,)),(19,2,1,()),(37,1,0,(19,)),(109,1,1,(11,))]
    five=[(79,1,4,()),(157,0,1,(79,)),(313,0,1,(157,))]
    for rows,b,q,K,L,wanted in [(binary,2,5,3,6,[61,119,577,1433,1491,2389,1203,1]),(five,5,2,7,3,[3,7,3,1])]:
        states,n=check(rows,b,q,K,L,raw=(q**K,b**L));z=[v[4] for v in states]
        assert z==wanted and z[-1]==1
        print('known',b,'normalized_defects',z,'delayed_windows',n)
    ordinary=[p for p,*_ in binary+five]
    assert (2**18+1)*(5**4+1)*prod(p+1 for p in ordinary)==2**19*5**4*prod(ordinary)


if __name__=='__main__':
    rng=Random(105220261216);windows=0
    for b,q in ((2,5),(5,2)):
        for _ in range(500):
            rows=synthetic(rng,b,q);K=sum(r[2] for r in rows)+8;L=0
            states,n=check(rows,b,q,K,L,raw=(q**K,b**L));windows+=n
            assert all(v[4]>0 for v in states)
    known();print('synthetic forests=1000 delayed_windows='+str(windows));print('PASS exact recurrence and delayed-parent identities; not an ESS proof')
