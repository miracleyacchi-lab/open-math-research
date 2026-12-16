"""Untrusted proposer: rotation of full receivers, arbitrary permutations
of both partial currents, via a coloured circulation on local packet types.
Every emitted plan is checked by Lean. A failed search is not a theorem."""
import os
for v in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:os.environ[v]='1'
import numpy as np, scipy.optimize, scipy.sparse
import math,itertools,sys,random,warnings
from collections import Counter, defaultdict
from bisect import bisect_left,bisect_right
from functools import lru_cache
warnings.filterwarnings("ignore",category=RuntimeWarning)
@lru_cache(None)
def states(m,d,mask):
 out=[]
 if d<0 or d>=m:return out
 for t in range(d+1):
  if mask:
   for h in range(d-t+1 if t else 1):
    out.append((t*(m+d-t-2*h),m,d,t,h))
  else:
   for n in [0]+list(range(d+1,m-d)):
    out.append((t*(m+d-t-n),m,d,t,n))
 return out
def fits(L,R,k,e,mask):
 _,m,d,t,n=L;_,M,D,T,N=R
 if mask:
  h=n;H=N
  if M>e or m>e or k<T+1 or k<h+1 or (h and d+1>k) or d-t+1>k or (T and D-H+1>k):return False
  for ln,w in [(h,d+1),(m-t,d-t+1),(m,h+1)]:
   for rn,rw in [(T,D-H+1),(M-H,T+1),(M,1)]:
    if ln+rn>e and w+rw>k:return False
  return True
 u=m-t-n;U=M-T-N
 if u<=e and n<=e and T+U<=e and d-t+1+d+1+D+1<=k:return True
 if u+n>e or T+U>e or d-t+1>k or (n and d+1>k) or (T and D+1>k) or T+1>k:return False
 if T+U+u+n>e and T+d-t+2>k:return False
 if T+U+n>e and T+d+2>k:return False
 if T+u+n>e and D+d-t+2>k:return False
 if T+n>e and D+d+2>k:return False
 return True

def slots(labels,rcvs,f,a,other,rng):
 # Assign each donor label in a class to a required receiver.
 order=list(range(len(labels)));rng.shuffle(order)
 match={}
 def dfs(g,seen):
  for idx in order:
   if idx in seen:continue
   i=labels[idx]
   if i==g or (i+f)%a==g or (other and other.get(g)==i):continue
   seen.add(idx)
   if idx not in match or dfs(match[idx],seen):
    match[idx]=g;return True
  return False
 if not all(dfs(g,set()) for g in rcvs):return None
 return {g:labels[idx] for idx,g in match.items()}
def extract(edges,nodes,donTypes,rcvTypes,f,rng):
 a=len(donTypes)
 byrec=defaultdict(list);bydon=defaultdict(list)
 for i,T in enumerate(rcvTypes):byrec[T].append(i)
 for i,T in enumerate(donTypes):bydon[T].append(i)
 for _ in range(24):
  for lst in list(byrec.values())+list(bydon.values()):rng.shuffle(lst)
  don=Counter();rcv=Counter()
  labels=defaultdict(list);lrc=defaultdict(list);rrc=defaultdict(list)
  state=[None]*a
  for T,i,j in edges:
   g=byrec[T][rcv[T]];rcv[T]+=1
   m,d=nodes[i][1:3]
   l=bydon[m,d][don[m,d]];don[m,d]+=1
   labels[i].append(l);state[l]=nodes[i]
   lrc[i].append(g);rrc[j].append(g)
  lhs={};rhs={}
  for k,ls in labels.items():
   l=slots(ls,lrc[k],f,a,None,rng)
   if l is None:break
   r=slots(ls,rrc[k],f,a,l,rng)
   if r is None:break
   lhs.update(l);rhs.update(r)
  else:
   code=[None]*a
   for g in range(a):
    i=rhs[g];j=lhs[g];_,m,d,t,n=state[i]
    assert i!=j and len({i,j,g,(g-f)%a})==4
    code[i]=(j,g,t,n)
   return code
 return None
def solve(a,b,c,r,f,mask,rng,limit,relax,rounds,debug=False):
 m=[(i+1)*r//a-i*r//a for i in range(a)]
 dt=[(m[i],m[i]+m[(i+f)%a]-b) for i in range(a)]
 rt=[(m[i],m[i-f]) for i in range(a)]
 D=Counter(dt);R=Counter(rt);sig=r*(a+b+c-2)-a*b*c
 if min(q for _,q in D)<0:return None
 req={T:(b-T[0])*(c-sum(T))-r+sum(T) for T in R}
 slack=sig-sum(max(0,-req[T])*R[T] for T in R)
 if slack<0:return None
 nodes=sorted(x for T in D for x in states(*T,mask));W=[x[0] for x in nodes]
 arcs=[]
 for T in R:
  k,e=b-T[0],c-sum(T)
  X=max(0,req[T]);margin=min(slack,relax)
  if e<=0 or k<=0:return None
  count=0
  for i,L in enumerate(nodes):
   low=X-L[1]*L[2]+L[0]
   for j in range(bisect_left(W,low),bisect_right(W,low+margin)):
    if i==j and D[L[1:3]]<2:continue
    if fits(L,nodes[j],k,e,mask):
     arcs.append((T,i,j));count+=1
  if not count:return None
 while arcs:
  ok={i for T,i,j in arcs}&{j for T,i,j in arcs}
  new=[(T,i,j) for T,i,j in arcs if i in ok and j in ok]
  if len(new)==len(arcs):break
  arcs=new
 if not arcs or set(R)!={T for T,i,j in arcs} or set(D)!={nodes[i][1:3] for T,i,j in arcs}:return None
 idx={k:i for i,k in enumerate(sorted(ok))}
 di={k:len(idx)+i for i,k in enumerate(D)}
 ri={k:len(idx)+len(D)+i for i,k in enumerate(R)}
 rhs=np.array([0]*len(idx)+list(D.values())+list(R.values()))
 N=len(arcs)
 if debug:print('vars',N,'constraints',len(rhs),'slack',slack,'mask',mask,'f',f,file=sys.stderr)
 if N>30000:return None
 I=[];J=[];V=[]
 for l,(T,i,j) in enumerate(arcs):
  I.extend([idx[i],idx[j],di[nodes[i][1:3]],ri[T]])
  J.extend([l]*4);V.extend([1,-1,1,1])
 A=scipy.sparse.csc_matrix((V,(I,J)),shape=(len(rhs),N))
 for it in range(rounds):
  cost=np.zeros(N) if it==0 else np.array([rng.random() for _ in arcs])
  res=scipy.optimize.milp(cost,integrality=1,constraints=scipy.optimize.LinearConstraint(A,rhs,rhs),
       options={'time_limit':limit,'threads':1,'mip_rel_gap':1.0})
  if res.x is None:return None
  x=np.rint(res.x).astype(int)
  if np.any(A@x!=rhs) or np.min(x)<0:return None
  edges=[arc for arcn,arc in enumerate(arcs) for _ in range(x[arcn])]
  plan=extract(edges,nodes,dt,rt,f,rng)
  if plan:return plan
 return None

def propose(a,b,c,stage=0,debug=False):
 r=(a*b*c+a+b+c-3)//(a+b+c-2);rng=random.Random(a*1000000+b*1000+c)
 for tr in range(1 if stage<=1 else 2):
  x,y=(a,b) if not tr else (b,a)
  seen=set()
  m=[(i+1)*r//x-i*r//x for i in range(x)]
  for f in range(1,x//2+1):
   key=tuple(sorted(Counter((v,m[(i+f)%x]) for i,v in enumerate(m)).items()))
   if key in seen:continue
   seen.add(key)
   if len(seen)>(1 if stage==0 else 4 if stage==1 else 5):break
   for mask in [True,False]:
    for delta in ([3] if stage==0 else [6,32]):
     plan=solve(x,y,c,r,f,mask,rng,0.08 if stage==0 else 0.25,delta,1 if stage==0 else 3,debug)
     if not plan:continue
     return tr,f,int(mask),[u for v in plan for u in v]
 return None
if __name__=='__main__':
 for line in sys.stdin:
  a,b,c=map(int,line.split())
  x=propose(a,b,c,int(sys.argv[1]) if len(sys.argv)>1 else 0,'debug' in sys.argv)
  if x:print(a,b,c,x[0],x[1],x[2],*x[3],flush=True)
  else:print(a,b,c,-1,flush=True)
