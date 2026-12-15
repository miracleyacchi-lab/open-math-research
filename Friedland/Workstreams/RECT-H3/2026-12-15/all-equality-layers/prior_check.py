from functools import lru_cache
from collections import Counter
import numpy as np
from base import null,elim
from prior_rank import rank
P=1009

@lru_cache(None)
def subset(weights,k):
    if k<0:return None
    dp={0:()}
    for w in weights:
        for n,ls in list(dp.items()):
            if n+w not in dp:dp[n+w]=ls+(w,)
    return dp.get(k)

def original(a,b,c):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c);return L,R,a*b-R

def dp_cost(t,r,stars):
    # exact characteristic-zero rank-r fixed-form incidence codimension
    dp={(0,0):0}
    for i in range(t):
        nd={}
        def add(p,q,c):
            nd[p,q]=min(nd.get((p,q),10**9),c)
        for (p,q),c in dp.items():
            k=r-p-q
            if i not in stars:add(p,q,c+p+q+int(k>0));continue
            add(p,q,c+p+q+2*k)
            if k>=1:
                add(p+1,q,c+r);add(p,q+1,c+r)
            if k>=2:add(p+1,q+1,c+p+q+1)
        dp=nd
    return min(dp.values())

def plan(t,L,u,v):
    # G3P: replace last odd demand by D+1, swap one bridge if u=3
    D=(t-1)*(L-t);C=t*(t-1);extra=u*D%2;endall=u*D+extra
    assert endall<=v*C
    slots=[{} for _ in range(v)];odd=[];moves=[]
    for j in range(v):
        start=j*C;end=start+C
        if start>=endall:break
        i=min(start//D,u-1)
        cut=(i+1)*D+(extra if i==u-1 else 0)
        if cut>=end:
            slots[j]={w:(i,) for w in range(1,t)};continue
        if cut==endall:
            want=cut-start;assert want%2==0
            use=subset(tuple(range(1,t)),want//2);assert use is not None
            slots[j]={w:(i,) for w in use};continue
        assert i+1<u
        off=cut-start
        if off%2==0:
            use=subset(tuple(range(1,t)),off//2);assert use is not None
            slots[j]={w:((i,) if w in use else (i+1,)) for w in range(1,t)}
        else:
            k=off//2;use=subset(tuple(range(2,t)),k)
            if use is None:
                if k==1:use=();moves.append((j+1,i+1,i))
                else:
                    assert k==C//2-2
                    use=tuple(range(2,t));moves.append((j-1,i,i+1))
            slots[j]={w:((i,) if w in use else (i+1,)) for w in range(2,t)}
            odd.append((j,i,i+1))
    for j,old,new in moves:
        assert slots[j][1]==(old,);slots[j][1]=(new,)
    if odd:
        if len(odd)==1:
            assert u==3 and extra
            j,a,b=odd[0]
            k=next(k for k in range(v) if len(slots[k])==t-1 and all(x==(2,) for x in slots[k].values()))
            slots[j][1]=(2,);slots[k][1]=(a,b)
        else:
            for k,(j,_,_) in enumerate(odd):
                _,a,b=odd[k-1]
                assert all(a not in s and b not in s for s in slots[j].values())
                slots[j][1]=(a,b)
    demands=[0]*u;gs=[{} for _ in range(u)];bridges=[0]*u
    for j,ss in enumerate(slots):
        for w,targets in ss.items():
            if len(targets)==1:
                s=targets[0];demands[s]+=2*w;gs[s][j]=gs[s].get(j,0)+2*w
            else:
                assert w==1 and len(targets)==2
                for s in targets:bridges[s]+=1
    for j,ss in enumerate(slots):
        for w,targets in ss.items():
            if len(targets)==2:
                for s in targets:assert j not in gs[s]
    for s in range(u):
        assert demands[s]+bridges[s]==D+(extra if s==u-1 else 0)
        assert bridges[s]==(0 if extra and s==u-1 else D%2)
        assert len(gs[s])<=(L+t-1)//t+1
        if len(gs[s])>(L+t-1)//t:assert 2 in gs[s].values()
    return slots,len(odd),len(moves)

def plan3(a,b,c):
    L,R,E=original(a,b,c);assert E==3*L-6
    n=3*c-R;assert n>0 and n%2
    u=n//2;v=c-u-1;H=L-3;m=(L-3)//2 # ceil((L-4)/2)
    assert 0<=m<=v
    ts=[1]*u+[2]+[3]*v
    slots=[{} for _ in ts]
    twos=[j for j in range(u+1,c)]
    ones=[j for j in range(u+1+m,c)]+[u]
    for j in range(u+1,u+1+m):slots[j][1]=(u,)
    n2=min(len(twos),u*(H//2));need1=u*H-2*n2
    assert need1<=len(ones)
    p=0;q=0
    for s in range(u):
        k=min(H//2,n2-p)
        for j in twos[p:p+k]:slots[j][2]=(s,)
        p+=k
        for j in ones[q:q+H-2*k]:slots[j][1]=(s,)
        q+=H-2*k
    assert p==n2 and q==need1
    return ts,slots

def literal(a,b,c,ts,slots,seed,actual=False):
    L,R,E=original(a,b,c)
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(R,a),dtype=np.int64);y=rng.integers(0,P,(R,b),dtype=np.int64)
    W=null(np.array([np.outer(xi,yi).ravel() for xi,yi in zip(x,y)]));assert len(W)==E
    IA=np.eye(a,dtype=np.int64);IB=np.eye(b,dtype=np.int64)
    arms=[]
    for i in range(sum(ts)):
        M=np.array([np.outer(x[i],z).ravel() for z in IB]+[np.outer(z,y[i]).ravel() for z in IA])@W.T%P
        _,piv=elim(M.T);arms.append(M[piv])
    groups=[];i=0
    for t in ts:groups.append(list(range(i,i+t)));i+=t
    co=[null(np.concatenate([arms[i] for i in g])) for g in groups]
    got_dims=[len(z) for z in co]; expected_dims=[max(0,E-t*L+t*(t-1)) for t in ts]
    assert got_dims==expected_dims,[(i,x,y) for i,(x,y) in enumerate(zip(got_dims,expected_dims)) if x!=y]
    off=np.cumsum([0]+[len(z) for z in co]);rows=[]
    Z=np.zeros((sum(ts),c),np.int64)
    for j,ids in enumerate(groups):
        Z[ids,j]=1
        for w,targets in slots[j].items():
            for s in targets:
                assert s!=j;Z[ids[len(ids)-1-w],s]=pow(17,len(ids)-w,P)
        for p,i in enumerate(ids):
            for k in ids[p+1:]:
                for l,m in [(i,k),(k,i)]:
                    val=np.outer(x[l],y[m]).ravel()@W.T%P;row=np.zeros(off[-1],np.int64)
                    for s in np.flatnonzero(Z[i]-Z[k]):
                        row[off[s]:off[s+1]]=(Z[i,s]-Z[k,s])*(co[s]@val%P)%P
                    rows.append(row)
    got=rank(np.array(rows),P);assert got==off[-1],(a,b,c,got,off[-1])
    print('restricted actual cross rank',a,b,c,got,'=',off[-1],'seed',seed,flush=True)
    if actual:
        M=np.concatenate([np.einsum('i,jk->jik',Z[i],arms[i]).reshape((-1,c*E)) for i in range(sum(ts))])
        got=rank(M,P);assert got==c*E,(a,b,c,got,c*E)
        print('original conormal rank nonzero epsilon',a,b,c,got,'=',c*E,'seed',seed,flush=True)

if __name__=='__main__':
    for i,abc in enumerate([(7,13,16),(8,60,99),(9,14,18)]):
        a,b,c=abc
        L,R,E=original(a,b,c)
        if E!=3*L-6 or (3*c-R)%2==0 or 3*c<=R:continue
        ts,ss=plan3(a,b,c);literal(a,b,c,ts,ss,1820+i,actual=i==0)
    for i,(a,b,c,t) in enumerate([(9,16,18,4),(10,47,69,4),(13,36,40,6)]):
        L,R,E=original(a,b,c);u=(t*c-R+t-2)//(t-1);v=c-u
        ss,nb,nm=plan(t,L,u,v)
        print('odd rounding schedule',a,b,c,t,u,nb,nm,flush=True)
        literal(a,b,c,[1]*u+[t]*v,[{} for _ in range(u)]+ss,(1903 if i==2 else 1900+i),actual=i==0)
