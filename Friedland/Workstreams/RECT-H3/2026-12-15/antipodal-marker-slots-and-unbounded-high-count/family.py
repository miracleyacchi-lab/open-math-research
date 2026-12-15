from random import Random

def q1(K,w,x):
    assert K>=4 and w>=K and 2<=x<=w+1
    s=w+x+1; q=1; B=K+w*(K-2); m=2*B-K; A=2*s; L=A+B-2
    E0=2*x*m+1
    C=(w+1)*m+(E0+K-1)//K
    R=s*m+q; N0=x*m+1; ell0=C-(w+1)*m; delta=K*ell0-2*N0
    assert -1<=delta<=K-2
    assert L<C<(A-1)*(B-1)
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    assert R*(L+C)-A*B*C==L+C-s*(delta+2)
    Klow=K;Khi=K-1
    # positive low receivers g=w,..,s-2; all have exactly one spare sender h=g+1
    assert x<=w+1
    assert K*(ell0-1)-2*(N0-1)==delta-(K-2)<=0
    assert (K-1)*(ell0-1)-2*(N0-1)<=0
    if delta>0:
        r=2*((delta+1)//2);d=r+2;n=(K*d-r)//2
        assert r<=m-1 and d<=ell0 and n<=N0
    return A,B,C,R,delta

def many(q,K,w):
    assert q>=2 and K>=16*q*q and w>=K
    s=q*(w+1);x=s-w-1;A=2*s;B=K+w*(K-2);m=2*B-K;L=A+B-2
    R=s*m+q; E=A*B-R
    C=(R-1)*L//(E+1)+1
    assert L<C<(A-1)*(B-1) and A<B<C
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    ell0=C-(w+1)*m;N=x*m+q-1;ell=ell0-1
    delta=K*ell-2*N
    r=2*((m-1)//2);d=r+2
    assert delta<=r and r<=m-1 and d<=ell
    for k in [K,K-1]:
        n=(k*d-r)//2
        assert n<=N and n>=r+1
    assert (q-1)*L<E<q*(L-q+1)
    return A,B,C,R,delta,r,ell

def explicit(q,K,w):
    A,B,C,R,delta,r,ell=many(q,K,w);s=A//2;m=R//s
    M=[m+int(h%(w+1)==w) for h in range(s)]
    assert sum(M)==R
    for g in range(s):
        FullIn=[(g-i)%s for i in range(1,w+1)]
        FullOut=[(g+i)%s for i in range(1,w+1)]
        assert sum(M[h]-m for h in [g]+FullIn)==1
        assert M[g]-B-sum(2*B-M[h]-2 for h in FullOut)==1
        h=(g+1)%s
        assert g!=h and (g-h)%s>w
        assert C-M[g]-sum(M[h] for h in FullIn)==ell
    return A,B,C

if __name__=='__main__':
    rng=Random(4601);co={}
    for _ in range(12000):
        K=rng.randrange(4,10**7);w=rng.randrange(K,K+10**8);x=rng.randrange(2,w+2)
        delta=q1(K,w,x)[-1]
        co['positive']=co.get('positive',0)+(delta>0)
        co['negative']=co.get('negative',0)+(delta<0)
        co['zero']=co.get('zero',0)+(delta==0)
    for _ in range(12000):
        q=rng.randrange(2,10**5);K=16*q*q+rng.randrange(10**10);w=K+rng.randrange(10**10);many(q,K,w)
    for q in range(2,5):
        K=16*q*q;explicit(q,K,K)
    print('PASS 12000 q=1 rounded-family exact checks',co,flush=True)
    print('PASS 12000 unbounded q,K,w exact checks; three explicit full+tag routing checks',flush=True)
    print('q=1 examples',*[q1(11,11,x) for x in [2,3,4]],sep='\n')
    print('q>=2 examples',*[many(q,16*q*q,16*q*q) for q in [2,3,10]],sep='\n')
