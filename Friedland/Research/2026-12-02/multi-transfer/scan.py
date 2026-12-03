from verify import gain,matching,grid_bound,split_bound
from base import exp,groups,qraw,transfer_gain
from functools import lru_cache
import numpy as np

@lru_cache(None)
def union_gain(a,b,r,ms,n):
    if not ms:return 0
    p,q=a-n,b-n;d=max(0,qraw(a,b,r,n))
    if not d:return 0
    # any subset of donors is permitted; retaining only donors within a one-sided disjoint packing yields an exact sum.
    cap=max(p,q);dp=[0]*(cap+1)
    for m in ms:
        g=min(m,p)*min(m,q)-m
        for k in range(cap,m-1,-1):dp[k]=max(dp[k],dp[k-m]+g)
    ans=max(dp)
    # exact union of any two tensor-product subspaces, even when total labels exceed p and q.
    for i,m in enumerate(ms):
        u,v=min(m,p),min(m,q);ans=max(ans,u*v-m)
        for n2 in ms[:i]:
            x,y=min(n2,p),min(n2,q)
            ans=max(ans,u*v+x*y-max(0,u+x-p)*max(0,v+y-q)-m-n2)
    # disjoint rectangles of at most two sizes, packed in horizontal or vertical bands
    from collections import Counter
    counts=Counter(m for m in ms if 2<=m<=min(p,q));types=sorted(counts)
    for m in types:
        ans=max(ans,min(counts[m],(p//m)*(q//m))*m*(m-1))
    if len(types)==2:
        m,n2=types
        for P,Q in ((p,q),(q,p)):
            for k in range(P//m+1):
                cand=min(counts[m],k*(Q//m))*m*(m-1)+min(counts[n2],((P-k*m)//n2)*(Q//n2))*n2*(n2-1)
                ans=max(ans,cand)
    return min(d,max(0,ans))

def assignment(a,b,c,r):
    M=groups(r,c);old,pi=matching(a,b,r,M,transfer_gain)
    targets=[[] for _ in M]
    for g,h in pi.items():targets[h].append(g)
    def w(h,gg):return union_gain(a,b,r,tuple(sorted(M[g] for g in gg)),M[h])
    v=[w(h,gg) for h,gg in enumerate(targets)];assert sum(v)==old
    # reassign a source if total lower bound strictly increases, including when its old contribution was nonzero.
    for iteration in range(c*3):
        change=False
        for g in range(c):
            h=pi[g];gg=[i for i in targets[h] if i!=g];loss=v[h]-w(h,gg);best=0;target=None
            for j in range(c):
                if j==g or j==h or v[j]>=max(0,qraw(a,b,r,M[j])):continue
                increase=w(j,targets[j]+[g])-v[j]-loss
                if increase>best:best=increase;target=j
            if target is not None:
                j=target;targets[h]=gg;targets[j].append(g);pi[g]=j;v[h]=w(h,gg);v[j]=w(j,targets[j]);change=True
        if not change:break
    assert sum(v)>=old
    d0=sum(max(0,qraw(a,b,r,m)) for m in M)
    return d0-old,d0-sum(v),pi,targets,v

if __name__=='__main__':
    total=improved=solved=oldzero=splitimprove=0;examples=[];best=0;newzero=[]
    for a in range(3,13):
      for b in range(a,23):
        for c in range(b,min((a-1)*(b-1),45)+1):
          r=exp(a,b,c);M=groups(r,c);types=set(M)
          if any(gain(a,b,r,m,n)>transfer_gain(a,b,r,m,n) for m in types for n in types):splitimprove+=1
          old,new,pi,targets,v=assignment(a,b,c,r);total+=1;oldzero+=old==0
          if new<old:
              improved+=1;solved+=new==0
              if new==0:newzero.append((a,b,c,r,old,new))
              if old-new>best:best=old-new;examples.append((a,b,c,r,old,new))
      print('a',a,'total',total,'improved',improved,'newzero',solved,'splitimprove',splitimprove,flush=True)
      union_gain.cache_clear();gain.cache_clear();split_bound.cache_clear()
    print('SUMMARY',dict(total=total,improved=improved,newzero=solved,oldzero=oldzero,splitimprove=splitimprove,max_improvement=best),flush=True)
    print('RECORDS',examples,flush=True);print('NEW_ZERO',newzero,flush=True)
