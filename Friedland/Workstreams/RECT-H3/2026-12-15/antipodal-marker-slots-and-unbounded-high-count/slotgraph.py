from collections import Counter
from itertools import combinations
from random import Random

def match(neighbors):
    """All left slots must match, using distinct right slots."""
    owner={}
    def put(i,seen):
        for v in neighbors[i]:
            if v in seen:continue
            seen.add(v)
            if v not in owner or put(owner[v],seen):
                owner[v]=i;return True
        return False
    for i in range(len(neighbors)):
        if not put(i,set()):return None
    return {i:v for v,i in owner.items()}

def half_graph(deg):
    n=sum(deg)//2
    assert 2*n==sum(deg) and min(deg)>=0 and max(deg)<=n
    # expand integer unit tokens, useful for regression only
    token=[i for i,e in enumerate(deg) for j in range(e)]
    slots=list(zip(token[:n],token[n:]))
    assert all(a!=b for a,b in slots)
    assert len(set(slots))<=len(deg)
    assert Counter(k for edge in slots for k in edge)==Counter({i:e for i,e in enumerate(deg) if e})
    return slots

def transport_graph(deg,marks):
    n=sum(deg)//2;K=len(deg)
    assert 2*n==sum(deg) and max(deg)<=n and len(marks)<=n
    out=[int(i in marks) for i in range(K)]
    assert all(a<=b for a,b in zip(out,deg))
    rem=n-sum(out)
    for i in range(K):
        a=min(rem,deg[i]-out[i]);out[i]+=a;rem-=a
    assert not rem
    inc=[a-b for a,b in zip(deg,out)]
    left=[i for i,e in enumerate(out) for _ in range(e)]
    right=[i for i,e in enumerate(inc) for _ in range(e)]
    mt=match([[j for j,b in enumerate(right) if a!=b] for a in left])
    assert mt is not None
    mat=Counter((a,right[mt[i]]) for i,a in enumerate(left))
    # integral support cycle cancellation via union-find path
    while True:
        adj=[[] for _ in range(2*K)];cyc=None
        for a,b in mat:
            u,v=a,K+b
            prev={u:None};stack=[u]
            while stack:
                z=stack.pop()
                for k in adj[z]:
                    if k not in prev:prev[k]=z;stack.append(k)
            if v in prev:
                arr=[(a,b)]
                cur=v
                while cur!=u:
                    p=prev[cur];arr.append((p,cur-K) if p<K else (cur,p-K));cur=p
                cyc=arr;break
            adj[u].append(v);adj[v].append(u)
        if cyc is None:break
        step=min(mat[e] for e in cyc[::2])
        for j,e in enumerate(cyc):
            mat[e]+=-step if j%2==0 else step
            if not mat[e]:del mat[e]
    assert len(mat)<=2*K-1
    slots=[e for e,num in mat.items() for _ in range(num)]
    assert len(slots)==n
    return slots

def layout(B,K,d,rs,groups,cap,mode='safe',exact=True):
    """rs per deficient coordinate 0..p-1; groups same length mapping tag->source."""
    p=len(rs);assert 1<=p<=K and len(groups)==p and min(rs)>=1 and max(rs)<d
    deg=[d-r for r in rs]+[d]*(K-p)
    eps=sum(deg)%2
    # if odd pad dummy covector when possible; else add one actual incidence.
    dummy=False
    if eps:
        if B>=K+1:
            deg.append(1);dummy=True
        else:
            deg[-1]+=1
    n=sum(deg)//2
    if max(deg)>n or n<d or n<p:return
    if min(deg[:p])>=2:
        slots=half_graph(deg)
    elif B>=2*len(deg)-1:
        slots=transport_graph(deg,set(range(p)))
    else:
        slots=half_graph(deg) # exact matching may still succeed
    mt=match([[j for j,e in enumerate(slots) if a in e] for a in range(p)])
    if mt is None:return
    free=set(range(n))-set(mt.values())
    src=sorted(set(groups)); sets={h:{a for a in range(p) if groups[a]==h} for h in src}
    requests={};allowed={}
    for h in src:
        aa=sets[h];b=max(rs[a] for a in aa)
        if b>cap[h]:return
        full_need=max(deg[a]+rs[a] for a in aa)
        safe={j for j in free if not (set(slots[j])&aa)}
        if mode=='blanket' and full_need<=cap[h]:
            requests[h]=full_need;allowed[h]=free
        else:
            requests[h]=b;allowed[h]=safe
    if sum(requests.values())>len(free):return
    if any(requests[h]>len(allowed[h]) for h in src):return
    if any(requests[h]+requests[k]>len(allowed[h]|allowed[k]) for h,k in combinations(src,2)):return
    targets=[h for h in src for _ in range(requests[h])]
    aa=match([sorted(allowed[h]) for h in targets])
    assert aa is not None
    per={h:[] for h in src}
    for i,h in enumerate(targets):per[h].append(aa[i])
    evals=[]
    for a,h in enumerate(groups):
        zz=[i for i in per[h] if a not in slots[i]][:rs[a]]
        assert len(zz)==rs[a]
        evals.append(zz)
    assert len(set(slots))<=B
    return slots,mt,evals,per,eps

def safe_bound(K,d,rs,groups,eps_dummy=True):
    p=len(rs);deg=[d-r for r in rs]+[d]*(K-p);eps=sum(deg)%2
    if eps and not eps_dummy:deg[-1]+=1
    n=(K*d-sum(rs)+eps)//2;T=n-p
    us=sorted(set(groups));b={h:max(rs[a] for a in range(p) if groups[a]==h) for h in us}
    f={h:sum(deg[a]-1 for a in range(p) if groups[a]==h) for h in us}
    return (sum(b.values())<=T and all(b[h]<=T-f[h] for h in us)
            and all(b[h]+b[k]<=T-min(f[h],f[k]) for h,k in combinations(us,2)))

if __name__=='__main__':
    rng=Random(4602);co=Counter();best={}
    for _ in range(10000):
        K=rng.randrange(3,23);B=K+rng.randrange(0,K+1);d=rng.randrange(3,25);p=rng.randrange(1,K+1)
        rs=[rng.randrange(1,d-1) for a in range(p)];groups=[rng.randrange(1+rng.randrange(1,p+1)) for a in range(p)]
        if r:=layout(B,K,d,rs,groups,{h:d+1 for h in groups}):
            co['safe']+=1;co['odd d']+=d%2;co['odd r somewhere']+=any(x%2 for x in rs)
            co['unequal']+=len(set(rs))>1;co['p near K']+=p>=K-1;co['odd parity']+=r[-1]
            if safe_bound(K,d,rs,groups,B>=K+1):co['arithmetic gate']+=1
        if r:=layout(B,K,d,rs,groups,{h:d+1 for h in groups},'blanket'):co['blanket']+=1
        # Verify arithmetic sufficient gate independently.
        if safe_bound(K,d,rs,groups,B>=K+1):
            # includes potential n<d; no actual theorem assertion there
            n=(K*d-sum(rs)+1)//2
            if n>=d:
                assert layout(B,K,d,rs,groups,{h:d+1 for h in groups}) is not None
    print('PASS 10000 uneven local graph regressions',co,flush=True)
    # Degree-one tags with large B.
    count=0
    for _ in range(3000):
        K=rng.randrange(3,17);d=rng.randrange(2,18);p=rng.randrange(1,K+1);rs=[rng.randrange(1,d) for a in range(p)]
        z=layout(2*K+1,K,d,rs,[0]*p,{0:d+1},'blanket')
        if z:count+=1
    print('PASS 3000 degree-one stress layouts; successful',count,flush=True)
