"""Independent exact GF(1009) check of routed actual normalized difference matrices.
Not a premise of the symbolic theorem; uses endpoint integer flow and raw factors.
"""
from collections import deque
from itertools import combinations
import numpy as np
from field import P,kernel,fast_rank

def flow(a,S,dem,cap,sup):
    # integer Edmonds-Karp
    A=2*a+2;s=2*a;t=s+1
    C=[[0]*A for _ in range(A)]
    for h in S:
        C[s][h]=sup[h]
        for g in range(a):
            if h!=g:C[h][a+g]=cap[g]
    for g in range(a):C[a+g][t]=dem[g]
    F=[r[:] for r in C]; total=0
    while True:
        par=[-1]*A;par[s]=s;q=deque([s])
        while q and par[t]<0:
            h=q.popleft()
            for g in range(A):
                if F[h][g]>0 and par[g]<0:par[g]=h;q.append(g)
        if par[t]<0:break
        g=t;v=10**9
        while g!=s:h=par[g];v=min(v,F[h][g]);g=h
        g=t
        while g!=s:h=par[g];F[h][g]-=v;F[g][h]+=v;g=h
        total+=v
    assert total==sum(dem.values())
    return {(h,g):C[h][a+g]-F[h][a+g] for h in S for g in range(a) if h!=g}

def run(a,b,c,T,offset,seed):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c)
    assert 3*R==T*c
    M=[R//a+(h<R%a) for h in range(a)]
    K=[b-m for m in M];D=sorted({(offset+i)%a for i in range(T-a)});S=sorted(set(range(a))-set(D));l=len(S);d=len(D)
    B=sum(K[g] for g in S)-sum(M[h]-1 for h in D)
    kp={g:B//l+(i<B%l) for i,g in enumerate(S)};m={g:K[g]-kp[g] for g in S}
    anc=dict(zip(D,[g for g in S if m[g]>=1][:d]));assert len(anc)==d
    Qs=set(anc.values());dem={g:2*kp[g]-T+1 if g in S else K[g]-T+2 for g in range(a)}
    cap={g:kp[g]-(g in Qs)-1 if g in S else K[g]-1 for g in range(a)}
    sup={h:M[h]-1 for h in S};F=flow(a,S,dem,cap,sup)
    ext=[g for g in S for j in range(m[g]-(g in Qs))]
    t=[2 if h in D else 1 for h in range(a)]
    V=[np.zeros((M[h],a),dtype=np.int64) for h in range(a)];routes={}
    vscale=17
    for h in D:
        V[h][1,anc[h]]=1
        for j in range(2,M[h]):
            g=ext.pop();V[h][j,g]=vscale;routes[h,j]=g
    assert not ext
    for h in S:
        j=1
        for g in range(a):
            for _ in range(F.get((h,g),0)):
                V[h][j,g]=vscale;routes[h,j]=g;j+=1
        assert j<=M[h]
    rng=np.random.default_rng(seed)
    Y=[rng.integers(P,size=(b,M[h]),dtype=np.int64) for h in range(a)]
    # distinct Vandermonde marks for all actual centres
    assert T<P
    Z=[];ct=1
    for h in range(a):
        Z.append(np.array([[1,i,i*i%P] for i in range(ct,ct+t[h])],dtype=np.int64));ct+=t[h]
    Pg=[kernel(y.T).T for y in Y];Qg=[kernel(z) for z in Z]
    assert all(Pg[g].shape==(K[g],b) for g in range(a))
    py=[[p@y%P for y in Y] for p in Pg]
    zz=[[z@q%P for z in Z] for q in Qg]
    widths=[K[g]*(3-t[g]) for g in range(a)]; W=sum(widths); starts=np.cumsum([0]+widths)
    rows=[]
    def lane(row,h,j,i,g,alpha):
        row[starts[g]:starts[g+1]]=alpha*np.outer(py[g][h][:,j],zz[g][h][i]).ravel()%P
    for h in range(a):
        for i in range(t[h]):
            for g in range(a):
                if h==g:continue
                row=np.zeros(W,dtype=np.int64);lane(row,h,i,i,g,1);rows.append(row)
            for j in range(M[h]):
                if j==i:continue
                row=np.zeros(W,dtype=np.int64)
                for g in range(a):
                    if h==g:continue
                    delta=(V[h][j,g]-V[h][i,g])%P
                    if delta:lane(row,h,j,i,g,delta)
                rows.append(row)
    Dm=np.array(rows);rnk=fast_rank(Dm)
    assert rnk==W,(a,b,c,T,offset,rnk,W)
    return Dm.shape,rnk
if __name__=='__main__':
    formats=[(4,12,15,5),(4,14,18,5),(4,16,21,5),(4,18,24,5),(4,20,27,5)]
    cnt=0
    for a,b,c,T in formats:
        for j in range(c//3):
            seed=6000000+10000*b+j
            sh,r=run(a,b,c,T,j*T,seed);cnt+=1
            print(a,b,c,T,j,seed,sh,r,'PASS')
    for a,b,c,T in [(5,16,21,6),(5,20,27,6),(7,33,39,9),(8,21,29,9),(9,80,145,12)]:
        L=a+b-2;R=(a*b*c+L+c-1)//(L+c)
        if not(3*R==T*c and c>L and a<T<3*a/2):continue
        seed=6000000+a*10000+b
        sh,r=run(a,b,c,T,0,seed);cnt+=1
        print(a,b,c,T,0,seed,sh,r,'PASS')
    print('PASS actual normalized GF ranks',cnt)
