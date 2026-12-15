from collections import Counter
from itertools import combinations
from math import ceil
import numpy as np
from base import null,elim
from prior_rank import rank
P=1009

def subset(weights,k):
    if k<0:return None
    dp={0:()}
    for w in weights:
        for n,ls in list(dp.items()):
            if n+w not in dp:dp[n+w]=ls+(w,)
    return dp.get(k)

def plan(t,L,u,v):
    D=(t-1)*(L-t); C=t*(t-1)
    assert u*D<=v*C
    # each slot uses doubled coordinates in undirected star units
    slots=[{} for _ in range(v)]; odd=[];moves=[]
    for j in range(v):
        start=j*C;end=start+C
        if start>=u*D:break
        i=start//D
        cut=(i+1)*D
        if cut>=end:
            slots[j]={w:(i,) for w in range(1,t)}
            continue
        if cut==u*D:
            want=cut-start
            assert want%2==0
            use=subset(range(1,t),want//2); assert use is not None
            slots[j]={w:(i,) for w in use};continue
        assert i+1<u
        off=cut-start
        if off%2==0:
            use=subset(range(1,t),off//2);assert use is not None
            slots[j]={w:((i,) if w in use else (i+1,)) for w in range(1,t)}
        else:
            k=off//2;use=subset(range(2,t),k)
            if use is None:
                if k==1:
                    use=();moves.append((j+1,i+1,i))
                else:
                    assert k==C//2-2,(t,k)
                    use=tuple(range(2,t));moves.append((j-1,i,i+1))
            slots[j]={w:((i,) if w in use else (i+1,)) for w in range(2,t)}
            odd.append((j,i,i+1))
    for j,old,new in moves:
        assert slots[j][1]==(old,)
        slots[j][1]=(new,)
    if odd:
        assert len(odd)==u//2>=2
        for k,(j,_,_) in enumerate(odd):
            _,a,b=odd[k-1]
            assert all(a not in s and b not in s for s in slots[j].values())
            slots[j][1]=(a,b)
    demand=[0]*u; groups=[{} for _ in range(u)]; bridges=[0]*u
    # Count ordinary crosses, bridge residuals and base group bound.
    for j,ss in enumerate(slots):
        for w,targets in ss.items():
            if len(targets)==1:
                s=targets[0];demand[s]+=2*w
                groups[s][j]=groups[s].get(j,0)+2*w
            else:
                assert w==1 and len(targets)==2
                for s in targets:
                    assert j not in groups[s]
                    bridges[s]+=1
    for s in range(u):
        assert demand[s]+bridges[s]==D and bridges[s]==D%2,(s,demand[s],bridges[s],D)
        # A source's possible extra touching group contains one size-two star.
        assert len(groups[s])<=ceil(L/t)+1
        if len(groups[s])>ceil(L/t):assert 2 in groups[s].values()
    return slots,len(moves),len(odd)

def original(a,b,c):
    L=a+b-2; R=(a*b*c+L+c-1)//(L+c); return L,R,a*b-R

def factors(a,b,R,seed):
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(R,a),dtype=np.int64);y=rng.integers(0,P,(R,b),dtype=np.int64)
    radial=np.array([np.outer(x[i],y[i]).ravel() for i in range(R)])
    W=null(radial);assert len(W)==a*b-R
    A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64)
    def arm(i):
        mat=np.array([np.outer(x[i],z).ravel() for z in B]+[np.outer(z,y[i]).ravel() for z in A])@W.T%P
        return mat
    return x,y,W,arm

def literal_boundary(a,b,c,t,seed):
    L,R,E=original(a,b,c);assert E==t*(L-t+1)
    u=(t*c-R)//(t-1);v=c-u;assert u+t*v==R
    slots,moves,bridges=plan(t,L,u,v)
    x,y,W,arm=factors(a,b,R,seed)
    S=[null(arm(i)) for i in range(u)];D=E-L
    assert all(len(s)==D for s in S)
    # Check every receiver's actual unique private interpolation.
    for j in range(v):
        ids=range(u+t*j,u+t*(j+1))
        assert rank(np.concatenate([arm(i) for i in ids]),P)==E
    rows=[];eps=17
    for j,ss in enumerate(slots):
        weights=np.zeros((t,u),np.int64)
        for w,targets in ss.items():
            i=t-1-w
            for s in targets:weights[i,s]=pow(eps,i+1,P)
        for i in range(t):
            for k in range(t):
                if i==k:continue
                xi=u+t*j+i;yk=u+t*j+k
                val=np.outer(x[xi],y[yk]).ravel()@W.T%P
                row=np.concatenate([(weights[i,s]-weights[k,s])*(S[s]@val%P)%P for s in range(u)])
                rows.append(row)
    got=rank(np.array(rows),P)
    assert got==u*D,(a,b,c,t,u,got,u*D)
    print('G3 literal compatibility rank',a,b,c,'t',t,'u',u,'shared stars',bridges,'moved stars',moves,'seed',seed,flush=True)

def match(slots,donors):
    ass={}
    def aug(k,seen):
        for d in donors:
            if d in slots[k] or d in seen:continue
            seen.add(d)
            if d not in ass or aug(ass[d],seen):
                ass[d]=k;return True
        return False
    for k in range(len(slots)):assert aug(k,set())
    return {d:slots[k] for d,k in ass.items()}

def route_adjacent(a,b,c,check_rank=False,seed=123):
    L,R,E=original(a,b,c);assert E in (2*L-1,2*L)
    u=max(0,2*c-R);v=c-u
    q=(L-1)//2 if u else 0
    groups=[(i,) for i in range(u)]+[(u+2*j,u+2*j+1) for j in range(v)]
    D=[E-s*L+s*(s-1) for s in map(len,groups)]
    assert sum(D)<=2*v
    route={};donors=list(range(u,c))
    if E==2*L:
        assert not u
        route={j:((j+1)%c,) for j in range(c)}
    else:
        for i in range(u):
            for j in donors[:q]:route[j]=(i,)
            donors=donors[q:]
        odd=[i for i in range(c) if D[i]%2]
        slots=[tuple(odd[j:j+2]) for j in range(0,len(odd),2)]
        route.update(match(slots,donors))
    if not check_rank:return
    x,y,W,arm=factors(a,b,R,seed)
    co=[null(np.concatenate([arm(i) for i in gr])) for gr in groups]
    assert [len(vv) for vv in co]==D
    rows=[]
    for j,targets in route.items():
        i,k=groups[j]
        for ii,kk in [(i,k),(k,i)]:
            val=np.outer(x[ii],y[kk]).ravel()@W.T%P
            rows.append(np.concatenate([v@val%P if p in targets else np.zeros(len(v),np.int64) for p,v in enumerate(co)]))
    got=rank(np.array(rows),P);assert got==sum(D),(a,b,c,E,got,sum(D))
    print('G4 normalized literal rank',a,b,c,'E-2L',E-2*L,'u',u,'rank',got,'seed',seed,flush=True)

if __name__=='__main__':
    for a in range(9,14):
      for b in range(a,20):
        L=a+b-2;R=a*b-4*(L-3)
        if L%2 and (R+6)%4==0:
            c=(R+6)//4
            assert not(b<c and 11*c<7*L)
    cases=[(7,8,9,3),(9,15,17,4),(9,32,39,4),(13,22,23,6),(11,24,27,5),(17,38,40,8)]
    for j,(a,b,c,t) in enumerate(cases):literal_boundary(a,b,c,t,8150+j)
    for j,(a,b,c) in enumerate([(5,7,8),(5,10,13),(6,9,16),(5,8,9),(5,9,10),(6,10,17)]):
        L,R,E=original(a,b,c)
        if E not in (2*L-1,2*L):continue
        route_adjacent(a,b,c,True,8700+j)
    # Extended arithmetic and sampled routing regression: see arithmetic.py.
