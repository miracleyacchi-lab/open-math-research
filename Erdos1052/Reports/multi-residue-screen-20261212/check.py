"""Exact modular screen. Standard-library Kosaraju and DAG DP; no prime-chain search."""
from collections import deque, Counter
from math import prod, isqrt
import json
P=(5,7,11,13,17); M=prod(P)
V=[x for x in range(M) if all(x%p for p in P) and all(x%p!=p-1 for p in P[1:])]
VS=set(V)
DATA={320:{(2,320):71,(2,2,320):1279},2000:{(2,2000):31,(2000,):1999},20480:{(2,20480):37,(20480,):20479}}
def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def canon(w):
 w=min(w[i:]+w[:i] for i in range(len(w)))
 return next(w[:i] for i in range(1,len(w)+1) if len(w)%i==0 and w==w[:i]*(len(w)//i))
def screen(m, spec):
 adj={v:[((k*v-1)%M,k) for k in (2,m) if (k*v-1)%M in VS] for v in V}
 rev={v:[] for v in V}
 for v in V:
  for w,k in adj[v]:rev[w].append(v)
 seen=set();order=[]
 for v in V:
  if v in seen:continue
  seen.add(v); stack=[(v,0)]
  while stack:
   u,i=stack[-1]
   if i==len(adj[u]):order.append(u);stack.pop();continue
   stack[-1]=(u,i+1);w=adj[u][i][0]
   if w not in seen:seen.add(w);stack.append((w,0))
 comp={};groups=[]
 for v in reversed(order):
  if v in comp:continue
  i=len(groups);g=[];stack=[v];comp[v]=i
  while stack:
   u=stack.pop();g.append(u)
   for w in rev[u]:
    if w not in comp:comp[w]=i;stack.append(w)
  groups.append(g)
 costs=[0]*len(groups); profiles=Counter();out=[{} for g in groups];indeg=[0]*len(groups)
 for i,g in enumerate(groups):
  internal={u:[(w,k) for w,k in adj[u] if comp[w]==i] for u in g}
  if any(k==m for u in g for w,k in internal[u]):
   assert all(len(internal[u])==1 for u in g)
   u=min(g);wrd=[];seen=set();s=u
   while u not in seen:
    seen.add(u);u,k=internal[u][0];wrd.append(k)
   assert u==s and len(seen)==len(g)
   word=canon(tuple(wrd));ell=spec[word];assert isprime(ell)
   for j in range(len(word)):
    A,B=1,0
    for k in word[j:]+word[:j]:A=A*k%ell;B=(k*B+1)%ell
    assert A==1 and B!=0
   costs[i]=(ell-1)*word.count(m);profiles[(word,ell,len(g))]+=1
  for u in g:
   for w,k in adj[u]:
    j=comp[w]
    if i!=j:
     if j not in out[i]:indeg[j]+=1
     out[i][j]=max(out[i].get(j,0),int(k==m))
 queue=deque(i for i,d in enumerate(indeg) if not d);dp=costs[:];done=0
 while queue:
  i=queue.popleft();done+=1
  for j,c in out[i].items():
   dp[j]=max(dp[j],dp[i]+c+costs[j]);indeg[j]-=1
   if not indeg[j]:queue.append(j)
 assert done==len(groups)
 R=max(P+tuple(spec.values()));D=M*prod(set(spec.values()));cut=R.bit_length()+1
 return dict(m=m,vertices=len(V),edges=sum(map(len,adj.values())),scc=len(groups),cycles=[list(k)+[v] for k,v in sorted(profiles.items())],D=D,screen_bound=max(dp),discard=cut,bound=max(dp)+cut)
if __name__=='__main__':print(json.dumps([screen(m,s) for m,s in DATA.items()],sort_keys=True))
