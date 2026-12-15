from pathlib import Path
import sys
sys.path[:0]=[str(Path(__file__).resolve().parent/'../h3_g44'),str(Path(__file__).resolve().parent/'../h3_g43'),str(Path(__file__).resolve().parent/'../h3_g39')]
from gates import basic, tagged, multi, pair_old
from family import star

def graph(K,d,p,r):
    # positive even d,r; p deficient vertices, equal r each.
    assert d>=4 and d%2==r%2==0 and 2<=r<=d-2 and 1<=p<=K-2
    es=[]
    def add(a,b,w):
        assert a!=b and w>0
        es.append((a,b,w))
    for a in range(0,p-1,2):
        add(a,a+1,1);add(a+1,a,d-r-1)
    free=list(range(p,K))
    if p%2:
        a=p-1
        if len(free)%2==0:
            b,c=free[:2];free=free[2:]
            add(a,b,(d-r)//2);add(b,c,(d+r)//2);add(c,a,(d-r)//2)
        else:
            b,c,e=free[:3];free=free[3:]
            add(a,b,d-r);add(b,c,r//2);add(b,e,r//2);add(c,e,d-r//2)
    if len(free)%2:
        a,b,c=free[:3];free=free[3:]
        add(a,b,d//2);add(b,c,d//2);add(c,a,d//2)
    for a,b in zip(free[::2],free[1::2]):add(a,b,d)
    deg=[0]*K
    for a,b,w in es:deg[a]+=w;deg[b]+=w
    assert deg==[d-r]*p+[d]*(K-p) and len(es)<=K
    assert all(any(a==i for a,b,w in es) for i in range(p))
    assert sum(w for a,b,w in es if min(a,b)>=p)>=r
    return es

def gate(A,B,C):
    z=basic(A,B,C)
    if not z:return
    R,m,q,K,j,H,e,G=z;M=m+1;D=M-B
    # choose p distinct markers per low target (p>=1).
    for v in range(2,min(j,D)+1):
        if j*H+(j+v-1)//v>q:continue
        for p in range(1,min(D//v,K-2)+1):
            r=max(2,2*((e+2*p-1)//(2*p)))  # minimal positive even per-tag gain
            if r+v*p>M:continue
            for d in range(r+2,C-m+1,2):
                n=(K*d-p*r)//2
                if p+r>n or n>R-m-H*M:continue
                # p+r chosen labels only, not whole shared source.
                return (*z,v,p,d,r,n)
def report():
    from collections import Counter
    co=Counter();best={}
    for A in range(6,182,2):
      for B in range(5,61):
       for C in range(A+B-1,min((A-1)*(B-1),5*A)):
        z=gate(A,B,C)
        if not z:continue
        R,m,q,K,j,H,e,G,v,p,d,r,n=z
        co['pass']+=1
        if star(A,B,C) or pair_old(A,B,C) or multi(A,B,C) or tagged(A,B,C):continue
        co['outside G43/44']+=1
        co['multi tags']+=p>1
        key=(p>1,n<m+1,r*p+v*p>m+1)
        item=(A*B*C,A,B,C,z)
        if key not in best or item<best[key]:best[key]=item;print('new best',key,item,flush=True)
    print(co,best,flush=True)
if __name__=='__main__':report()
