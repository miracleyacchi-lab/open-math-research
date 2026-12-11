"""Independent CRT vertex generation, NetworkX SCC and node-split DAG longest path."""
import itertools,json,math
import networkx as nx
from sympy import isprime
P=[5,7,11,13,17]; M=math.prod(P)
V=set()
for rr in itertools.product(*[range(1,p if p==5 else p-1) for p in P]):
 V.add(sum(r*(M//p)*pow(M//p,-1,p) for p,r in zip(P,rr))%M)
results=[]
for m,ells in [(320,[71,1279]),(2000,[31,1999]),(20480,[37,20479])]:
 G=nx.DiGraph();G.add_nodes_from(V)
 for a,b in itertools.product(V,[2,m]):
  t=(b*a-1)%M
  if t in V:G.add_edge(a,t,k=b)
 cc=list(nx.strongly_connected_components(G));C=nx.condensation(G,cc);weight={};profile={}
 for i,c in enumerate(cc):
  H=G.subgraph(c);weight[i]=0
  if not any(v['k']==m for _,_,v in H.edges(data=True)):continue
  assert all(H.out_degree(x)==H.in_degree(x)==1 for x in H)
  cy=next(nx.simple_cycles(H)); labels=[G[cy[j]][cy[(j+1)%len(cy)]]['k'] for j in range(len(cy))]
  choices=[]
  for d in range(1,len(cy)+1):
   if len(cy)%d or any(labels[j]!=labels[j%d] for j in range(len(cy))):continue
   for ell in ells:
    assert isprime(ell)
    # Check the affine block acts by a nonzero translation for every residue,
    # not just the coefficient formula; test all cyclic phases.
    good=True
    for start in range(d):
     word=(labels*2)[start:start+d]
     def F(x):
      for k in word:x=(k*x-1)%ell
      return x
     shift=F(0)
     if not shift or any(F(x)!=(x+shift)%ell for x in range(ell)):
      good=False;break
    if good:choices.append(((ell-1)*labels[:d].count(m),d,ell))
   if choices:break
  assert choices
  cost,d,ell=min(choices);weight[i]=cost
  w=tuple(labels[:d]);w=min(w[j:]+w[:j] for j in range(d));key=(w,ell,len(c));profile[key]=profile.get(key,0)+1
 mapping=C.graph['mapping'];D=nx.DiGraph()
 for i in C.nodes:D.add_edge((i,0),(i,1),weight=weight[i])
 for a,b,z in G.edges(data=True):
  i,j=mapping[a],mapping[b]
  if i==j:continue
  u,v=(i,1),(j,0);old=D[u][v]['weight'] if D.has_edge(u,v) else 0
  D.add_edge(u,v,weight=max(old,int(z['k']==m)))
 R=max(P+ells);bound=nx.dag_longest_path_length(D);discard=R.bit_length()+1
 results.append(dict(m=m,vertices=len(V),edges=G.number_of_edges(),scc=len(cc),cycles=[list(k)+[v] for k,v in sorted(profile.items())],D=M*math.prod(ells),screen_bound=bound,discard=discard,bound=bound+discard))
print(json.dumps(results,sort_keys=True))
