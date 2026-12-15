from explore import fmt
from tags import graph

def arithmetic(K,w,x):
    assert K>=4 and w>=2 and 2<=x<=w+1 and (4-8*w*x)%K==0
    s=w+x+1;A=2*s;B=K+w*(K-2);m=2*B-K
    assert m%1==0
    C=(w+1)*m+(2*x*m+4)//K
    R=s*m+1;L=A+B-2
    assert (2*x*m+4)%K==0
    assert L<C<(A-1)*(B-1)
    assert R*(L+C)-A*B*C==L+C-4*s
    assert 0<=L+C-4*s<L+C
    assert fmt(A,B,C)[2:5]==(R,m,1)
    ell0=C-(w+1)*m;N0=R-(w+1)*m
    assert K*ell0-2*N0==2
    assert K*(ell0-1)-2*(N0-1)==4-K
    assert (K-1)*(ell0-1)-2*(N0-1)<=0
    assert ell0>=4 and N0>=2*K-1
    # senders h=g+1 for g>=w; high or predecessor of high.
    # at most w+1 positive targets, h>=w+1>=s-1-w.
    assert s-1-w<=w+1
    assert x<=w+1
    return A,B,C,R,ell0,N0

if __name__=='__main__':
    from random import Random
    rng=Random(4503)
    for _ in range(10000):
        K=2*rng.randrange(2,10**5)+1
        w=(2*rng.randrange(1,10000)+1)*K+1
        lo=(w+1)//2;x=lo+((K+1)//2-lo)%K
        A,B,C,R,l,N=arithmetic(K,w,x)
        assert A!=B and l>2*B-K+1
    print('PASS 10000 arbitrary unbounded odd K exact integer arithmetic',flush=True)
