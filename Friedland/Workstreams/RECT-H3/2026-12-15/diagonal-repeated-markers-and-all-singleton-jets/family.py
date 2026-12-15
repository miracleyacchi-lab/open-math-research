from random import Random
def narrow(K):
    assert K>=4 and K%2==0
    A=2*K;B=2*K-2;C=12*K-20;m=3*K-4;R=K*m+K//2;L=A+B-2
    assert L<C<(A-1)*(B-1)
    assert R*(L+C)-A*B*C==4*K
    assert A*B*C-(R-1)*(L+C)==12*(K-2)
    ell=C-2*m-1;N=R-2*m-1
    assert K*ell-2*N==6*K-14 and (K-1)*ell-2*N==-1
    assert K*ell-2*N<=2*m-1
    return A,B,C,R
def line(K,w,d,A):
    assert K>=2 and w>=K and 0<=d<=K-2 and A>=w+K+2
    m=1+w*(K-1)+d;B=m+K;L=A+B-2;C=m*L//K;R=A*m
    assert L<C<(A-1)*(B-1)
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    ell=C-(w+1)*m;N=R-(w+1)*m
    assert ell>=m and K*ell-N<=d*m
    return A,B,C,R
if __name__=='__main__':
    rng=Random(4806);odd=0
    for _ in range(12000):
        K=2*rng.randrange(2,10**12);narrow(K)
        K=rng.randrange(2,10**10);w=K+rng.randrange(10**11);d=rng.randrange(K-1);A=w+K+2+rng.randrange(10**12)
        a,b,c,r=line(K,w,d,A);odd+=bool(a%2 and b%2)
    for K in range(2,50):
        for w in range(K,K+10):
            for d in range(K-1):
                line(K,w,d,w+K+2)
    print('PASS narrow 12000 and line 12000 gigantic, 11760 small, odd-odd big',odd)
    print('narrow K4, line K3 w3 d1 A9/11',narrow(4),line(3,3,1,9),line(3,3,1,11))
