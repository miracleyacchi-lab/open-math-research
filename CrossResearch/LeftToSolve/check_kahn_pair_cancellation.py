from itertools import product
from random import Random
from check_kahn_resonant_ratios import rank, inv

# Direct permanent calculation with bit-mask DP; columns may repeat.
def per(A,p):
    n=len(A); f={0:1}
    for i in range(n):
        g={}
        for mask,a in f.items():
            for j,b in enumerate(A[i]):
                if not(mask>>j&1):
                    v=mask|(1<<j);g[v]=(g.get(v,0)+a*b)%p
        f=g
    return f.get((1<<n)-1,0)

def repeated(A,e,p):
    return per([[r[j] for j,m in enumerate(e) for _ in range(m)] for r in A],p)

def count_vectors(n):
    for e in product(range(3),repeat=n):
        if sum(e)==n:yield e

def pair_checks():
    rng=Random(127); count=0
    for p in (3,5,7,11):
        for n in range(3,8):
            for _ in range(10):
                A=[[rng.randrange(p) for j in range(n)] for i in range(n)]
                for i in range(2,n):A[i][1]=A[i][0]
                d=(A[0][0]-A[0][1])%p; h=(A[1][0]-A[1][1])%p
                E=tuple(rng.choice(list(count_vectors(n-2))))
                P20=repeated(A,(2,0)+E,p);P02=repeated(A,(0,2)+E,p);P11=repeated(A,(1,1)+E,p)
                R=[r[2:] for r in A[2:]]
                assert (P20+P02-2*P11-2*d*h*repeated(R,E,p))%p==0
                count+=1
    print('pair cancellation identities',count,'PASS')

def rank_one_checks():
    count=0; singular=0
    for p,N in ((3,5),(5,5),(7,4)):
        for n in range(1,N+1):
            E=list(count_vectors(n))
            for d in product(range(p),repeat=n):
                A=[[ (1+(d[i] if i==j else 0))%p for j in range(n)] for i in range(n)]
                if rank(A,p)<n:singular+=1;continue
                # Use the explicit pair-cancellation witness construction:
                zeros=[j for j,a in enumerate(d) if not a]
                assert len(zeros)<=1
                if zeros:
                    z=zeros[0];rest=[j for j in range(n) if j!=z]
                    keep=[z] if n%2 else [z,rest.pop()]
                    if n%2:rest=[j for j in range(n) if j not in keep]
                    tail=[1] if n%2 else [2,0]
                elif n%2==0:
                    rest=list(range(n));keep=[];tail=[]
                elif any(a!=-1%p for a in d):
                    keep=[next(j for j,a in enumerate(d) if a!=-1%p)]
                    rest=[j for j in range(n) if j not in keep];tail=[1]
                else:
                    assert n>=3
                    keep=list(range(3));rest=list(range(3,n));tail=[2,1,0]
                assert len(rest)%2==0
                R=[[A[i][j] for j in keep] for i in keep]
                assert (repeated(R,tail,p) if keep else 1)!=0,(p,n,d,keep,tail)
                assert any(repeated(A,e,p) for e in E),(p,n,d)
                count+=1
    print('invertible J+diagonal matrices',count,'singular skipped',singular,'PASS')

if __name__=='__main__':pair_checks();rank_one_checks()
