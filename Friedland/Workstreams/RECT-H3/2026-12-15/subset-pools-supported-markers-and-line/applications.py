from improved import *
from markers import markgate
import random
A,B,C=18,11,79;M=[16]*5+[17]*4;F=[[1],[6],[0],[7],[2],[3],[0],[5],[4]];p=[3,4,8,4,1,8,3,2,1];d=[1,2,1,2,1,2,2,3,2]
a=details(A,B,C,M,F,p,d)
assert sum(x[0] for x in a[0])==1 and not any(x[0] for x in a[1]);print('positive derivative recycling',A,B,C,a[:2])
for K in range(9,100009):
    B=2*K;M=3*K-1;D=M-B;f=K-2;d=D-f;cap=M*(d+2)
    assert d==1 and cap//K==8 and cap%K==K-3 and 3*cap>=26*K and cap<10*K
print('local pool infinite-family arithmetic 100000 instances PASS')
A,B,C=14,27,172;M=[44]*6+[45];F=[{1,2},{2,3},{3,4},{4,5},{5,6},{0,6},{0,1}];ass=[{3:1},{0:1},{1:1},{2:1},{2:1,3:1},{4:2},{5:2}]
L,s,R,m,q,de,D,k,ell=fmt(A,B,C);K=[2*B-v for v in M];d=[M[h]-B-sum(K[g]-2 for g in F[h]) for h in range(s)]
for h in range(s):assert sum(ass[h].values())<=d[h] and h not in ass[h] and not F[h].intersection(ass[h])
for g in range(s):
    fs=[h for h in range(s) if g in F[h]];l=C-M[g]-sum(M[h] for h in fs);n=R-M[g]-sum(M[h] for h in fs);u=sum(a.get(g,0) for a in ass);kp=K[g]-u
    for h in range(s):
        if g in ass[h]:assert l<=M[h]-sum(ass[h].values())
    z=min(u,kp-1);assert kp*l<=2*n-u and n-l>=z+(kp-1-z)//2
print('marker full graph with multiple destinations',A,B,C,ass,'PASS')
# arithmetic check of automatic line inequality with arbitrary full main counts M>=K
rng=random.Random(20261215);co=Counter()
for i in range(150000):
    K=rng.randint(2,100);M=[rng.randint(K,5*K) for _ in range(rng.randint(0,5))];a=[rng.randrange(K-1) for _ in M];N=rng.randint(0,5*K);T=N+sum(M);P=sum(z*(w+2) for z,w in zip(M,a))+2*N
    if P<K:continue
    l=rng.randint(1,P//K);v=T-l;assert v>=0
    if 2*(v+1)<K:
        avail=N+sum(z for z,w in zip(M,a) if w+2*(v+1)<K)
        assert avail<v+1,(K,M,a,N,l,v,avail)
        co['old line gate not automatic from count, new exclusion applies']+=1
    co['valid budgets']+=1
print('automatic-line arithmetic',dict(co),'PASS')
