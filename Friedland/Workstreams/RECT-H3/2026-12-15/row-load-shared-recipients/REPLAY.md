# Reproduction for row-load shared recipients
The local package contains check.py, replay.py, boundary.py, check.log, replay.log, boundary.log, baseline.py, prior.py. The first two imports in check.py refer to the prior comparison algorithms packaged in the 35267ce... run's local ordered-vertex-block-transfers ZIP (baseline.py and check.py renamed prior.py; prior.py imports baseline). Those algorithms are only used in the comparative scan, not the proofs or rank replays. For repository context see Friedland/Workstreams/RECT-H3/2026-12-15/partial-packet-hessian-deficit and ordered-vertex-block-transfers at fixed commit 35267ce538b7b558d296e5babe1ccdd97501dfd2. All logs below were observed in this run; no new finite rank certificates are dependencies of either theorem.

## check.py
```python
from collections import Counter
from functools import lru_cache
from baseline import test
from prior import split

@lru_cache(None)
def pattern(u,v,h,num):
    rows=[[j for j in range(v,u) if i!=j and (i<v+h or j<v+h)] if i>=v else [] for i in range(u)]
    sel=[]; used=[0]*u
    for _ in range(num):
        i=min((i for i in range(u) if used[i]<len(rows[i])),key=lambda i:(used[i],i))
        sel.append((i,rows[i][used[i]]));used[i]+=1
    active={i for edge in sel for i in edge}
    return tuple(sel),tuple(1+used[i] for i in sorted(active))

def row_load(A,B,g,weights):
    load=[0]*A
    for W in [(g,)*g]+list(weights):
        if len(W)>A:return False
        for i,w in zip(sorted(range(A),key=lambda i:load[i]),sorted(W,reverse=True)):
            load[i]+=w
    return max(load)<=B

def plan(a,b,c,s):
    L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;g,Y=divmod(E,L);K=r-g*c
    n=c-s;u=g+1;A=a-g;B=b-g
    if g<2 or n<2 or s<1 or s>K or not Y or u>A:return None
    donor=0;v=0;gain=0;slots=[]
    for j in range(n):
        left=Y;chunks=[];weights=[]
        while left and donor<s:
            N=u-v;total=N*(N-1)
            if not total:
                donor+=1;v=0;continue
            h=next((h for h in range(1,N+1) if h*(2*N-h-1)>=left),N)
            e=min(left,h*(2*N-h-1));edges,W=pattern(u,v,h,e)
            if not row_load(A,B,g,weights+[W]):
                lo=0;hi=e
                while lo<hi:
                    mid=(lo+hi+1)//2
                    if row_load(A,B,g,weights+[pattern(u,v,h,mid)[1]]):lo=mid
                    else:hi=mid-1
                if not lo:break
                e=lo;edges,W=pattern(u,v,h,e)
            chunks.append((donor,v,h,edges));weights.append(W);left-=e;gain+=e;v+=h
            if v>=u-1:donor+=1;v=0
            else:break
        slots.append(chunks)
        if donor>=s:break
    eta=s*max(L-Y,g*(g+1))-gain
    assert eta>=0
    return eta,gain,slots

def scan(amax=18,bmax=32):
    counts=Counter();new=[];improved=[]
    for a in range(4,amax+1):
      for b in range(a,bmax+1):
       for c in range(b+1,(a-1)*(b-1)):
        L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;g,Y=divmod(E,L);K=r-g*c;S=K*L-c*Y
        counts['all_shapes']+=1
        if g<2 or not Y or K<1:continue
        k=next((k for k in range(1,a) if k*(L-k)>=r),a)
        if k==a:continue
        prev=test(a,b,c)[1];ss=split(a,b,c);prev=min(prev,ss[0]) if ss is not None else prev
        if prev<=0:continue
        C=g*(g+1);V=max(L-Y,C);smax=min(K,c-2)
        if smax<1:continue
        sset={smax,max(1,smax-1),min(smax,c*Y//(V+Y)),min(smax,c*Y//(V+Y)+1)}
        shape_improved=False
        for s in sorted(sset):
          if s<1:continue
          lower=max(0,s*V-min(s*C,(c-s)*Y))+(K-s)*(L-k)-S
          if lower>=prev:continue
          counts['attempts']+=1
          result=plan(a,b,c,s)
          if result is None:continue
          eta,gain,slots=result;bound=eta+(K-s)*(L-k)-S
          if bound<prev:
            shape_improved=True;improved.append((a,b,c,s,prev,bound,eta,g,Y,S))
            if bound<=0:
                new.append((a,b,c,s,prev,bound,eta,g,Y,S));counts['closed']+=1
                if (g*c+s)*L-eta<c*E:counts['Hessian_needed']+=1
                else:counts['direct']+=1
                if S==0:counts['perfect']+=1
                if not ((a in (4,5) and c==b+1) or (a==4 and b%2==0 and c==b+2) or (a==6 and b%2==0 and c==b+4)):counts['open_child']+=1
                if any(len(slot)>1 for slot in slots):counts['multi_donor']+=1
                break
        if shape_improved:counts['improved_formats']+=1
    print(counts,flush=True);print('perfect', [z for z in new if z[-1]==0],flush=True);print('new',new[:30],flush=True);print('first improved',improved[:15],flush=True)
    return new
if __name__=='__main__':scan()
```
## replay.py (requires numpy)
```python
import numpy as np
from check import plan, row_load, pattern
P=1009

def echelon(A,reduced=False):
 A=np.array(A,dtype=np.int64,copy=True)%P;n,m=A.shape;piv=[];j=0
 for k in range(m):
  hits=np.flatnonzero(A[j:,k])
  if not len(hits):continue
  i=j+int(hits[0]);A[[i,j]]=A[[j,i]];A[j,k:]=A[j,k:]*pow(int(A[j,k]),-1,P)%P
  start=0 if reduced else j+1;idx=np.flatnonzero(A[start:,k])+start;idx=idx[idx!=j]
  if len(idx):A[idx,k:]=(A[idx,k:]-A[idx,k,None]*A[j,k:])%P
  piv.append(k);j+=1
  if j==n:break
 return A,piv

def rank(A):return len(echelon(A)[1])

def check(a,b,c,s,seed):
 eta,gain,slots=plan(a,b,c,s);L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;g,Y=divmod(E,L);K=r-g*c;S=K*L-c*Y
 n=c-s;m=g*c+s
 rng=np.random.default_rng(seed);x=rng.integers(1,P,(r,a));y=rng.integers(1,P,(r,b));rad=np.einsum('ij,ik->ijk',x,y).reshape(r,a*b)%P
 RR,piv=echelon(rad,True);assert len(piv)==r
 free=[i for i in range(a*b) if i not in piv]
 def quot(w):
  w=np.asarray(w).reshape(-1,a*b)%P;return (w[:,free]-w[:,piv]@RR[:r,free])%P
 Ix=np.eye(a,dtype=np.int64);Iy=np.eye(b,dtype=np.int64)
 R=[quot([np.outer(Ix[j],y[i]) for j in range(1,a)]+[np.outer(x[i],Iy[j]) for j in range(1,b)]) for i in range(r)]
 assert all(rank(v)==L for v in R)
 groups=[];start=0
 for size in [g]*n+[g+1]*s:groups.append(list(range(start,start+size)));start+=size
 Z=np.zeros((r,c),np.int64);cross=[[] for _ in range(c)]
 for j,grp in enumerate(groups):
  for i in grp:Z[i,j]=1
 for j,grp in enumerate(groups[:n]):
  target=(j+1)%n
  for i,v in enumerate(grp):Z[v,target]=i+1
  cross[target].extend((u,v) for u in grp for v in grp if u!=v)
 for j,chunks in enumerate(slots):
  for donor,v,h,edges in chunks:
   grp=groups[n+donor]
   for i,u in enumerate(grp[v:v+h]):Z[u,j]=i+1
   cross[j].extend((grp[u],grp[v]) for u,v in edges)
 local=0
 for i,grp in enumerate(groups):
  T=np.vstack([R[j] for j in grp]);base=min(E,len(grp)*L-len(grp)*(len(grp)-1));assert rank(T)==base
  if cross[i]:
   C=quot([np.outer(x[u],y[v]) for u,v in cross[i]]);assert rank(np.vstack([T,C]))==base+len(C),(i,base,len(C))
  local+=base+len(cross[i])
 assert local==m*L-eta
 if m<r:Z[m:]=rng.integers(0,P,(r-m,c))
 M=np.vstack([np.einsum('j,kl->kjl',Z[i],R[i]).reshape(L,c*E) for i in range(r)])
 rk=rank(M[:m*L]);assert rk>=local,(rk,local)
 full=rank(M) if m<r else rk;assert full==c*E
 print((a,b,c),'s',s,'eta',eta,'selected',rk,'>=',local,'full',full,'/',c*E,'S',S,'max high donors per low',max(map(len,slots)),flush=True)
if __name__=='__main__':
 for j,(a,b,c,s) in enumerate([(7,9,10,6),(8,8,11,7),(8,9,13,8),(7,15,19,14),(9,12,21,15)]):check(a,b,c,s,20261215+j)
 g=2;A=B=5;E1=[(0,1),(1,0),(0,2)];W1=(3,2,1);E2=[(0,1),(0,2)];W2=(3,1,1)
 W=[(2,2),W1,W2];Es=[[(0,1),(1,0)],E1,E2];load=[0]*A;cols=[];label=1
 for weights,edges in zip(W,Es):
  t=len(weights);x=np.zeros((t,A),dtype=np.int64)
  for j,i in zip(sorted(range(t),key=lambda i:-weights[i]),sorted(range(A),key=lambda i:load[i])):
   x[j,i]=1;load[i]+=weights[j]
  y=np.array([[pow(label+i,k,P) for k in range(B)] for i in range(t)],dtype=np.int64);label+=t
  cols.extend(np.outer(x[i],y[j]).ravel() for i,j in [(i,i) for i in range(t)]+list(edges))
 assert max(load)<=B and rank(cols)==len(cols)==15
 print('local strict 5x5 packing:',load,'rank',rank(cols),'/',len(cols))
```

## boundary.py
```python
from math import gcd,isqrt
from collections import Counter

def tri(n):
    z=isqrt(1+4*n);return z*z==1+4*n and z%2==1

count=Counter()
for g in range(2,201):
 C=g*(g+1)
 for q in range(1,C+1):
  if C%q:continue
  delta=C//q
  actual=all(tri(j*delta) for j in range(q+1))
  expected=q==1 or q==2 and tri(C//2)
  assert actual==expected
  count['denominators']+=1
for g in range(2,31):
 C=g*(g+1)
 for j in range(1,21):
  if j%2 and not tri(C//2):continue
  Y=j*C//2;L=C+Y
  for a in range(2*g+1,(L+2)//2+1):
   b=L+2-a
   num=a*b*L;den=g*L+Y
   if num%den:continue
   c=num//den-L
   if not b<c<(a-1)*(b-1):continue
   r=(a*b*c+L+c-1)//(L+c);E=a*b-r
   assert E==g*L+Y and r*L==c*E
   s=r-g*c;n=c-s
   assert s*C==n*Y and s>0 and n>0
   D=(j+1)//2
   assert a-g>=g+1 and b-g>=g+D*(g+1)
   if j%2:assert s%j==0 and n%2==0
   else:assert s==n*(j//2)
   count['boundary_formats']+=1
print(count)
```

## Observed output excerpts
```
Counter({'all_shapes': 56305, 'attempts': 13764, 'improved_formats': 2011, 'closed': 151, 'open_child': 151, 'multi_donor': 151, 'direct': 134, 'Hessian_needed': 17, 'perfect': 2})
perfect [(14, 18, 40, 24, 48, 0, 0, 3, 18, 0), (18, 26, 84, 60, 72, 0, 0, 3, 30, 0)]
(7, 9, 10) s 6 eta 4 selected 360 >= 360 full 360 / 360 S 18 max high donors per low 2
(8, 8, 11) s 7 eta 21 selected 385 >= 385 full 385 / 385 S 21 max high donors per low 2
(8, 9, 13) s 8 eta 16 selected 494 >= 494 full 494 / 494 S 16 max high donors per low 2
(7, 15, 19) s 14 eta 33 selected 1007 >= 1007 full 1007 / 1007 S 33 max high donors per low 3
(9, 12, 21) s 15 eta 12 selected 1071 >= 1071 full 1071 / 1071 S 12 max high donors per low 3
local strict 5x5 packing: [3, 3, 3, 2, 4] rank 15 / 15
Counter({'boundary_formats': 7117, 'denominators': 4998})
```
No claims of exhaustive global comparison, full H3, or independent third-party review. The saved code blocks were transcribed from the run, not separately reexecuted after GitHub save; use the local package for executed copies and complete logs.