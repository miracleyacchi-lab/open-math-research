from circulation import *
def solveit(a,b,c,rad=0,tol=0,lim=.18,debug=False,num=2,depth=0,seed=0):
 r=(a*b*c+a+b+c-3)//(a+b+c-2);sig=r*(a+b+c-2)-a*b*c
 rng=random.Random(a*1000000+b*1000+c+seed)
 m=list(range(max(1,r//a-rad),min(b,r//a+rad+2))) if r%a or rad>0 else [r//a]
 pair=[(p,s) for p in m for s in m if 0<=p+s-b and p+s<c and (b-s)*(c-p-s)-r+p+s>=-sig]
 if not pair:return
 nodes=[]
 for p,s in pair:
  d=p+s-b
  if depth==0:ns={0,d+1}
  elif depth==1:ns={0,p-d-1,d+1}
  elif depth==2:ns={0,*list(range(d+1,p-d))}
  else:ns={0,p-d-1}
  for n in sorted(ns):
   if n and not d<n<p-d:continue
   for u in states(p-n,d,True):
    nodes.append((*u,n))
 nodes=sorted(nodes)
 W=[q[0] for q in nodes]
 aux=lambda i: (nodes[i][5],nodes[i][2]) if nodes[i][5] else (0,0)
 kind=lambda i:(nodes[i][1]+nodes[i][5],b+nodes[i][2]-nodes[i][1]-nodes[i][5])
 sets=sorted(set(aux(i) for i in range(len(nodes))))
 if len(sets)<2:return
 arcs=[]
 for T in pair:
  p,s=T;K=b-s;E=c-s-p;X=K*E-r+s+p
  for n,y in sets:
   if n and (n>E or y+1>K):continue
   if n*y-X>sig:continue
   for i,L in enumerate(nodes):
    low=max(0,X-n*y)-L[1]*L[2]+L[0];high=low+min(tol,sig+min(0,X-n*y))
    for j in range(bisect_left(W,low),bisect_right(W,high)):
     if fits(L[:5],nodes[j][:5],K,E-n,True) or (n and fits(L[:5],nodes[j][:5],K-y-1,E,True)):
      arcs.append((T,i,j,(n,y)))
   if len(arcs)>50000:return
 while arcs:
  ok={i for T,i,j,A in arcs}&{j for T,i,j,A in arcs}
  types=({T for T,i,j,A in arcs}&{kind(i) for i in ok})
  auxs=({A for T,i,j,A in arcs}&{aux(i) for i in ok})
  ms={s for p,s in types}&{p for p,s in types}
  if not ms or min(ms)*a>r or max(ms)*a<r:return
  new=[(T,i,j,A) for T,i,j,A in arcs if i in ok and j in ok and kind(i) in types and kind(j) in types and T in types and T[0] in ms and T[1] in ms and A in auxs and aux(i) in auxs and aux(j) in auxs]
  if len(new)==len(arcs):break
  arcs=new
 if not arcs:return
 idx={k:i for i,k in enumerate(sorted(ok))}
 dx={k:len(idx)+i for i,k in enumerate(sorted(types))}
 mx={k:len(dx)+len(idx)+i for i,k in enumerate(sorted(ms))}
 ex={k:len(dx)+len(idx)+len(mx)+i for i,k in enumerate(sorted(auxs))}
 rhs=np.array([0]*(len(idx)+len(dx)+len(mx)+len(ex))+[a,r])
 N=len(arcs)
 if debug:print('vars',N,'constraints',len(rhs),'slack',sig,'ms',ms,'types',types,file=sys.stderr)
 if N>15000:return
 I=[];J=[];V=[]
 for l,(T,i,j,A) in enumerate(arcs):
  p,s=T
  I.extend([idx[i],idx[j],dx[T],dx[kind(i)],mx[p],mx[s],ex[A],ex[aux(i)],len(rhs)-2,len(rhs)-1])
  J.extend([l]*10);V.extend([1,-1,1,-1,1,-1,1,-1,1,p])
 mat=scipy.sparse.csc_matrix((V,(I,J)),shape=(len(rhs),N))
 for it in range(num):
  cost=np.zeros(N) if it==0 else np.array([rng.random() for _ in arcs])
  res=scipy.optimize.milp(cost,integrality=1,constraints=scipy.optimize.LinearConstraint(mat,rhs,rhs),
       options={'time_limit':lim,'threads':1,'mip_rel_gap':1.0})
  if res.x is None:return
  x=np.rint(res.x).astype(int)
  if np.any(mat@x!=rhs) or np.min(x)<0:return
  edges=[arc for arcn,arc in enumerate(arcs) for _ in range(x[arcn])]
  if debug:print('got',Counter(T for T,i,j,A in edges),file=sys.stderr)
  heads=defaultdict(list);tails=defaultdict(list);don=defaultdict(list);rcv=defaultdict(list)
  for l,(T,i,j,A) in enumerate(edges):
   heads[T[1]].append(l);tails[T[0]].append(l)
   don[T].append(l);rcv[T].append((i,j,A))
  if any(len(heads[q])==1 and heads[q]==tails[q] for q in heads):continue
  for tries in range(50):
   sigma={};states_used={}
   for q in heads:
    for _ in range(20):
     rng.shuffle(tails[q])
     if all(i!=j for i,j in zip(heads[q],tails[q])):break
    else:break
    sigma.update(zip(heads[q],tails[q]))
   if len(sigma)!=a:continue
   labels=defaultdict(list);lrecv=defaultdict(list);rrecv=defaultdict(list);auxr=defaultdict(list);auxd=defaultdict(list)
   for T in don:
    rng.shuffle(don[T])
    for k,(i,j,A) in zip(don[T],rcv[T]):
     lrecv[i].append(sigma[k]);rrecv[j].append(sigma[k]);auxr[A].append(sigma[k])
     labels[i].append(0)
   for T in don:
    rng.shuffle(don[T]);at=0
    for i in labels:
     if kind(i)!=T:continue
     labels[i]=don[T][at:at+len(labels[i])]
     at+=len(labels[i])
     for k in labels[i]:
      states_used[k]=nodes[i];auxd[aux(i)].append(k)
   def match(labels,rcvs,other):
    order=list(range(len(labels)));rng.shuffle(order)
    match={}
    def dfs(g,seen):
     for idx in order:
      if idx in seen:continue
      i=labels[idx]
      if i==g or sigma[i]==g or any(obj.get(g)==i for obj in other):continue
      seen.add(idx)
      if idx not in match or dfs(match[idx],seen):
       match[idx]=g;return True
     return False
    if not all(dfs(g,set()) for g in rcvs):return None
    return {g:labels[idx] for idx,g in match.items()}
   left={};right={};extra={}
   for i in labels:
    l=match(labels[i],lrecv[i],[])
    if l is None:break
    v=match(labels[i],rrecv[i],[l])
    if v is None:break
    left.update(l);right.update(v)
   else:
    for A in auxd:
     t=match(auxd[A],auxr[A],[left,right])
     if t is None:break
     extra.update(t)
    else:
     out=[None]*a
     for g in range(a):
      i=right[g];j=left[g];W,m0,d0,t,h,n=states_used[i]
      out[i]=[m0+n,sigma[i],j,g,extra[g],t,h,n]
     return [u for v in out for u in v]
def propose(a,b,c,rad=0,tol=1,depth=0,trans=0,num=1,lim=.1):
 x,y=(a,b) if trans==0 else (b,a)
 v=solveit(x,y,c,rad,tol,lim,'debug' in sys.argv,num,depth)
 if v:return [trans]+v
if __name__=='__main__':
 for row in sys.stdin:
  a,b,c=map(int,row.split())
  print(a,b,c,*(propose(a,b,c,*map(int,sys.argv[1:6])) or [-1]),flush=True)
