"""Exact support enumeration for grouping the smallest dimension of (5,3t,6t+6).
Group permutations are quotiented by sorting sizes. No MILP or floating point.
Other two group-axis choices are excluded by the proof for t>=4.
"""
from itertools import combinations_with_replacement
from collections import Counter
import networkx as nx

def scan(t,swap):
 a,b,c,r=3*t,5,6*t+6,10*t
 if swap:a,c=c,a
 counts=Counter(); sols=[]
 for m in combinations_with_replacement(range(min(a-1,c)+1),b):
  if sum(m)!=r:continue
  counts['partitions']+=1
  B=[v*(v-1) for v in m]; D=[(a-v)*(c-v)-r+v for v in m];q=[a-v for v in m]
  if min(D)<0:continue
  cols=[]
  for j in range(b):
   cs=[]
   for mask in range(1<<b):
    if mask>>j&1:continue
    inds=[i for i in range(b) if mask>>i&1]
    if any(B[i]==0 or q[j]<=1 for i in inds):continue
    if sum(m[i] for i in inds)>c-m[j]:continue
    if sum(min(B[i],m[i]*(q[j]-1)) for i in inds)<D[j]:continue
    cs.append(tuple(inds))
   if not cs:break
   cols.append(cs)
  if len(cols)<b:continue
  counts['column_feasible_partitions']+=1
  order=sorted(range(b),key=lambda j:len(cols[j]));opts=[cols[j] for j in order]
  left=[[sum(m[i]*(q[j]-1) for j in order[pos:] if any(i in o for o in cols[j])) for i in range(b)] for pos in range(b+1)]
  def rec(pos,available,selected):
   if any(available[i]+left[pos][i]<B[i] for i in range(b)):return False
   if pos==b:
    counts['all_capacity_feasible_graphs']+=1
    G=nx.DiGraph();G.add_node('s');G.add_node('t')
    for i in range(b):G.add_edge('s',('r',i),capacity=B[i]);G.add_edge(('c',i),'t',capacity=D[i])
    for j,inds in selected:
     for i in inds:G.add_edge(('r',i),('c',j),capacity=m[i]*(q[j]-1))
    f,flow=nx.maximum_flow(G,'s','t')
    if f!=sum(B):return False
    C=[[flow[('r',i)].get(('c',j),0) for j in range(b)] for i in range(b)]
    assert all(sum(C[i])==B[i] for i in range(b)) and all(sum(C[i][j] for i in range(b))==D[j] for j in range(b))
    assert all(C[i][j]<=m[i]*(q[j]-1) for i in range(b) for j in range(b)) and all(C[i][i]==0 for i in range(b))
    assert all(sum(m[i] for i in range(b) if C[i][j])<=c-m[j] for j in range(b))
    sols.append((m,C));return True
   j=order[pos]
   for inds in opts[pos]:
    cap=[available[i]+(m[i]*(q[j]-1) if i in inds else 0) for i in range(b)]
    if rec(pos+1,cap,selected+[(j,inds)]):return True
   return False
  if rec(0,[0]*b,[]):break
 print(t,'swapped' if swap else 'normal',dict(counts),'witness',sols[:1],flush=True)
 return bool(sols)
if __name__=='__main__':
 for t in range(4,16):
  for swap in [False,True]:scan(t,swap)
