"""Exact numerical regressions only. Does not test actual tangent ranks."""
def arithmetic(a,b,c):
    L,N = a+b-2,a*b
    r = (N*c+L+c-1)//(L+c)
    E = N-r
    return N,L,r,E,r*L-c*E
def diff(e,N,L,r,K):
    return e*(N-e)-e*(L+1)-(r-e)*(2*K-e+2)
def gate(M,t,m,H,L,E):
    q = t*M*(L-m)//(E-H)+1
    assert 1 <= q <= t*M-H+m-M
    return q
for v in [*range(10,1010),10**12,10**30]:
    a,b,c=12,52*v,117*v
    N,L,r,E,sigma=arithmetic(a,b,c)
    assert (r,E,sigma)==(432*v-25,192*v+25,95*v-250)
    assert 3*L<E<4*(L-3) and 8*(L-8)<=r-1<9*(L-9)
    assert max(diff(e,N,L,r,9) for e in range(1,9))==-608*v+244<0
    for m,cap,bound in [(1,5,3),(2,12,5),(3,18,8)]:
        H=(r*m-sigma-1)//(c-L+m)
        assert H<=cap and gate(m,9,m,cap,L,E)<=bound
    assert 8*(N-8)+7*r>=18*r
    for M in (1,2,3):
        for t in range(1,13-M):
            e=t*M-18
            if e*(E-18)>t*M*(L-M):
                assert (M,t)==(3,9)
                R=r-t
                assert 8*(a+b-8)<=R<9*(a+b-9)
                assert 18*(R-7)<8*N+7*R
print("radial: 1002 ray samples and old-gate comparisons PASS")
cnt=[0,0]
for a in [40,41,50,64,75,100,125,150,200]:
    for b in [a,2*a,5*a,a*a,10000*a]:
        L=a+b-2
        top=(a-1)*(b-1)-1
        for c in sorted(set([2*L,2*L+1,3*L,7*L,top//2,2*top//3,top-100,top])):
            if not 2*L<=c<=top:continue
            N,L,r,E,sigma=arithmetic(a,b,c)
            if E<=L:continue
            for m in range(1,a//25+1):
                Hmax=(r*m-sigma-1)//(c-L+m)
                if E<2*L:Hmax=min(Hmax,m+(2*m*(E-L)-1)//L)
                for H in range(m+(E<2*L),Hmax+1):
                    M=m if E>=2*L else 1
                    z=E-H
                    s0=z-L+m
                    t=(H-m+M)*z//(M*s0)+1
                    q=gate(M,t,m,H,L,E)
                    assert t+M<=a and 4*q<=a
                    cnt[int(E>=2*L)]+=1
print("radial: uniform small-contact gates (E<2L, E>=2L) PASS",cnt)
