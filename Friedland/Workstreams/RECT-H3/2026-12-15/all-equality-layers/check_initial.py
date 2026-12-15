from prior_check import dp_cost, original, subset, literal
from functools import lru_cache
from collections import Counter,defaultdict
from math import ceil
def delta(t,r):return max(0,2*t-r)**2//4

def plan(a,b,c,t):
    L,R,E=original(a,b,c)
    assert E==t*(L-t+1) and t>=4
    n=t*c-R
    u,q=divmod(n,t-1)
    assert u>=1 and 1<=q<=t-2
    s=t-q;v=c-u-1
    D=(t-1)*(L-t);Ds=q*(L-2*t+q+1)
    odd=D%2;odd_special=odd and u%2
    assert not odd or q%2==u%2
    h=(Ds+1)//2-odd_special
    # special demand: one reserved star from each of distinct t-groups
    if t==4:
        m,r=divmod(h,3)
        weights=[3]*m+([r] if r else [])
    else:
        w=max(q,3)
        m,r=divmod(h,w)
        assert r<=m and w+1<=t-1
        weights=[w+1]*r+[w]*(m-r)
    assert sum(weights)==h and len(weights)<v
    sizes=[1]*u+[s]+[t]*v
    slots=[{} for _ in sizes]
    rest={j:list(range(1,t)) for j in range(u+1,c)}
    for j,w in zip(range(u+1,c),weights):
        slots[j][w]=(u,)
        rest[j].remove(w)
    untrim=u+1+len(weights)
    exceptional=(u+len(weights) if t==4 and weights and weights[-1]<3 else None)
    special_bridge=odd and u==2
    if special_bridge:
        assert s==2
        slots[u][1]=(0,1)
    else:
        rest[u]=list(range(1,s))
    # bad subset-sum block placed wholly first bin; clean untrimmed first block,
    # special owner wholly in first pair to avoid bridge other-owner overlap.
    order=[]
    if odd_special:order.extend([untrim,u])
    if exceptional is not None:order.append(exceptional)
    order+= [j for j in rest if j not in order]
    if not odd:
        lengths=[D//2]*u;targets=[(j,) for j in range(u)]
    elif special_bridge:
        lengths=[D-1];targets=[(0,1)]
    else:
        lengths=[D]*(u//2)+([(D+1)//2] if odd_special else [])
        targets=[(2*j,2*j+1) for j in range(u//2)]+([(u-1,u)] if odd_special else [])
    assert sum(lengths)<=sum(sum(z) for z in rest.values())
    # sequential complete subset sums; each bin longer than any block
    bins=[[] for _ in lengths];bi=0;left=lengths[0]
    for j in order:
        if bi==len(lengths):break
        ws=tuple(rest[j]);cap=sum(ws)
        if cap<=left:
            bins[bi].extend((j,w) for w in ws)
            left-=cap
            if left==0:
                bi+=1
                if bi<len(lengths):left=lengths[bi]
        else:
            use=subset(ws,left);assert use is not None,(a,b,c,t,j,left,ws)
            bins[bi].extend((j,w) for w in use)
            bi+=1
            if bi<len(lengths):
                remain=[w for w in ws if w not in use]
                bins[bi].extend((j,w) for w in remain)
                left=lengths[bi]-sum(remain);assert left>0
    assert bi==len(lengths)
    if not odd:
        for tar,bb in zip(targets,bins):
            for j,w in bb:slots[j][w]=tar
    else:
        reserved=[]
        for i,(tar,bb) in enumerate(zip(targets,bins)):
            full=[j for j in order if j>u and (j,1) in bb and all((j,w) in bb for w in rest[j])]
            if not special_bridge:
                j=untrim if i==0 and odd_special else full[0]
                assert j in full
                bb.remove((j,1));reserved.append(j)
            if i==len(bins)-1 and odd_special:
                for j,w in bb:slots[j][w]=(u-1,)
                continue
            # choose subset H in bin, using an intact complete subset-sum block;
            # actual weights, not just abstract capacity.
            H=(D-1)//2
            # dynamic subset sum of list positions (duplicate weights allowed)
            dp={0:()}
            for ix,(j,w) in enumerate(bb):
                for val,ls in list(dp.items()):
                    if val+w<=H and val+w not in dp:dp[val+w]=ls+(ix,)
                if H in dp:break
            assert H in dp
            choose=set(dp[H])
            for ix,(j,w) in enumerate(bb):slots[j][w]=(tar[0] if ix in choose else tar[1],)
        if not special_bridge:
            assert len(reserved)>=2
            for i,j in enumerate(reserved):
                slots[j][1]=targets[i-1] if not odd_special else targets[i-1]
    # check actual clean bridge requirements incl other source owner
    ordin=[defaultdict(list) for _ in range(u+1)];bridges=[0]*(u+1);count=[0]*(u+1)
    for j,ss in enumerate(slots):
        for w,tar in ss.items():
            for x in tar:
                assert j!=x
                if len(tar)==1:ordin[x][j].append(w);count[x]+=2*w
                else:assert w==1;bridges[x]+=1
    for j,ss in enumerate(slots):
        for w,tar in ss.items():
            if len(tar)==2:
                p,z=tar
                assert j not in ordin[p] and j not in ordin[z]
                assert z not in ordin[p] and p not in ordin[z]
    for i in range(u+1):
        d=D if i<u else Ds
        assert count[i]+bridges[i]>=d
        assert count[i]+bridges[i]<=d+1
        assert bridges[i]<=1 and (not bridges[i] or count[i]==d-1)
        A=a-sizes[i];B=b-sizes[i]
        assert R-sizes[i]-bridges[i]>=A+B-1
        for r in range(2,min(A,2*t-1)+1):
            if i<u:
                # proportional estimate over all nested groups
                loss=sum((sum(2*w for w in ws)*delta(sizes[j],r)/(sizes[j]*(sizes[j]-1))) for j,ws in ordin[i].items())
                # exact integral bound below is stronger for test
                loss=sum(sizes[j]+sum(2*w for w in ws)-cached_cost(sizes[j],r,tuple(sizes[j]-1-w for w in ws)) for j,ws in ordin[i].items())
            else:
                loss=sum((2*w-min(3,w) if r==2 else max(0,2*w-2*r+1)) for ws in ordin[i].values() for w in ws)
            assert (A-r)*(B-r)>=loss+int(r==2 and bridges[i]),(a,b,c,t,i,r,loss,A,B)
    return sizes,slots,u,q,bridges
cached_cost=lru_cache(None)(dp_cost)
def cases():
    # exact interval arithmetic, sample constructive schedules by remainder and parity
    cnt=Counter();samples=Counter();sample_cases={}
    for a in range(9,75):
      for b in range(a,170):
       L=a+b-2
       for t in range(4,(a+1)//2):
        E=t*(L-t+1);R=a*b-E
        lo=max(b+1,(R-1)*L//(E+1)+1);hi=min((a-1)*(b-1)-1,R*L//E)
        for c in range(lo,hi+1):
         n=t*c-R
         if n<=0:continue
         u,q=divmod(n,t-1)
         if not q:continue
         assert original(a,b,c)==(L,R,E)
         cnt['nondivisible']+=1
         if ((n+t-2)//(t-1))*L>t*c:cnt['old budget fails']+=1
         ds=(t-1)*(L-t)%2
         key=t,q,ds,u%2, u==2,((n+t-2)//(t-1))*L>t*c
         if samples[key]<2:
          sizes,slots,_,_,br=plan(a,b,c,t)
          samples[key]+=1
          cnt['sample bridges']+=sum(br)//2
          sample_cases.setdefault((t,q,ds,u%2,u==2),(a,b,c,t))
    print('interval arithmetic',dict(cnt),'constructive samples',sum(samples.values()),flush=True)
    print('sample examples',list(sample_cases.values())[:20],flush=True)
if __name__=='__main__':cases()
