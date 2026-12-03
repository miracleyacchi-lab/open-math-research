from math import prod,lcm
from itertools import product,combinations
from collections import Counter
import json,sys

def graph_setup(rs):
 M=prod(rs);T=lcm(*(next(i for i in range(1,p) if pow(2,i,p)==1) for p in rs));V=[x for x in range(M) if all(x%p not in (0,p-1) for p in rs)];idx={x:i for i,x in enumerate(V)}
 maps={h:[idx.get((pow(2,h,M)*x-1)%M,-1) for x in V] for h in range(1,T,2)}
 return M,T,V,maps

def tarjan(maps,hs):
 out=[maps[h] for h in hs];N=len(out[0]);idx=[-1]*N;low=[0]*N;active=[False]*N;comp=[-1]*N;stack=[];groups=[];cnt=0
 for r in range(N):
  if idx[r]>=0:continue
  idx[r]=low[r]=cnt;cnt+=1;active[r]=True;stack.append(r);dfs=[[r,0]]
  while dfs:
   x,i=dfs[-1]
   if i==len(hs):
    dfs.pop()
    if low[x]==idx[x]:
     g=[]
     while True:
      y=stack.pop();active[y]=False;comp[y]=len(groups);g.append(y)
      if x==y:break
     groups.append(g)
    if dfs:low[dfs[-1][0]]=min(low[dfs[-1][0]],low[x])
    continue
   dfs[-1][1]+=1;y=out[i][x]
   if y<0:continue
   if idx[y]<0:
    idx[y]=low[y]=cnt;cnt+=1;active[y]=True;stack.append(y);dfs.append([y,0])
   elif active[y]:low[x]=min(low[x],idx[y])
 # verify component rank and internal outgoing counts, no need to trust SCC for positive conclusions
 rec=set();cycles=[];branch=[]
 for ci,g in enumerate(groups):
  internal={x:[] for x in g}
  for x in g:
   for h,arr in zip(hs,out):
    y=arr[x]
    if y<0:continue
    assert comp[y]<=ci
    if comp[y]==ci:internal[x].append((h,y));rec.add(h)
  if len(g)==1 and not internal[g[0]]:continue
  if not all(len(internal[x])==1 for x in g):branch.append(len(g));continue
  x=g[0];seen=set();w=[]
  for _ in g:
   assert x not in seen;seen.add(x);h,x=internal[x][0];w.append(h)
  assert x==g[0]
  cycles.append(dict(length=len(g),word=w))
 return dict(labels=list(hs),cyclic_labels=sorted(rec),cyclic_components=len(cycles)+len(branch),branching=sorted(branch),cycles=sorted(cycles,key=lambda v:v['length']))

def main():
 M,T,V,maps=graph_setup((7,11,13,17));res=[]
 for line in open('certificates120.csv'):
  z=list(map(int,line.strip().split(',')));hs=z[1:]
  if z[0]!=2 or all(h%3==0 for h in hs):continue
  v=tarjan(maps,hs);assert not v['branching'];res.append(v)
  print(hs,'rec',v['cyclic_labels'],'cycles',v['cyclic_components'],file=sys.stderr)
 full=[]
 for c in (1,3):
  three=[h for h in range(c,T,4) if h%3==0]
  for h in range(c,T,4):
   if h%3==0:continue
   v=tarjan(maps,sorted(three+[h]));
   if not v['branching']:full.append(v);print('FULL',v['labels'],'rec',v['cyclic_labels'],file=sys.stderr)
 print(json.dumps(dict(modulus=M,period=T,states=len(V),pairs=res,full=full),indent=2))
if __name__=='__main__':main()
