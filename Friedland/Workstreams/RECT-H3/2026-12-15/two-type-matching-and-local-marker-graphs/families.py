from routing import params,route,match
from marker_route import gate
from tags import graph
from explore import fmt

def family1(s,u,B):
    assert s>=3 and u>=1 and B>=100*s*(s+u)**2
    A=2*s;C=B+2*s+2*u-1;L=A+B-2;R=s*(B+u)+(s+1)//2
    assert L<C<(A-1)*(B-1) and A<B
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    q=(s+1)//2;ns,Ms,Ks,Ds,G=params(A,B,C)
    assert ns==(s-q,q) and Ms==(B+u,B+u+1)
    assert 0<Ds[1]<=G[1][0] and G[0][0]<Ds[0]<=G[0][1]
    return A,B,C

def family2(w,s):
    assert w>=2 and w+4<=s<=2*w+2
    A=2*s;B=2*w+4;m=4*w+4;R=s*m+1;C=(s+w+1)*m//2+1;L=A+B-2
    assert A>B and L<C<(A-1)*(B-1)
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    assert fmt(A,B,C)[2:5]==(R,m,1)
    M=[m]*(s-1)+[m+1];K=[4]*(s-1)+[3]
    F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
    tags=[{} for _ in M]
    for g in range(w,s-1):tags[g+1][g]=1
    for h in range(s):
        assert sum(tags[h].values())<=M[h]-B-sum(K[g]-2 for g in F[h])
        assert all(g!=h and g not in F[h] for g in tags[h])
    for g in range(s):
        ell=C-M[g]-sum(M[h] for h in range(s) if g in F[h]);N=R-M[g]-sum(M[h] for h in range(s) if g in F[h])
        de=K[g]*ell-2*N
        if w<=g<s-1:
            assert de==2 and ell>m+1 and N>=7 and ell>=4
        else:assert de<=0
    return A,B,C,M,F,tags

if __name__=='__main__':
    from random import Random
    rng=Random(4502)
    for _ in range(2000):
        s=rng.randint(3,10**5);u=rng.randint(1,10**6);B=100*s*(s+u)**2+rng.randrange(10**10)
        family1(s,u,B)
    # avoid constructing gigantic explicit graphs for arithmetic samples
    for w in range(2,80):
        for s in range(w+4,2*w+3):family2(w,s)
    for K in range(3,100):
      for p in range(1,K-1):
       for d,r in [(4,2),(12,6),(32,30)]:
        graph(K,d,p,r)
    print('PASS family1 exact arithmetic 2000; family2',sum(w-1 for w in range(2,80)),'explicit edge assignments; local graph 14259 checks',flush=True)
