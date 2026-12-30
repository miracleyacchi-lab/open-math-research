#!/usr/bin/env python3
"""SOURCE ONLY bounded integer special-only planning on 12 previously not-found ordered-color candidates from 13 known ordinary
method-obstruction candidates. Fixed genuine source special-class choices
from exact capacity DP, then MILP for original packet weights and special
groups to actual allowed recipients. Conservative margin if possible,
otherwise direct aggregate capacity + exact seat placement. All positive
assignments independently reconstructed/checked using Python integers,
including actual per-position ordinary and special row weights, injected
seats, and exterior enough. No rank search; no solver negatives are proofs.
"""
import os
os.environ['OMP_NUM_THREADS']='1'
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
from pathlib import Path
import json,hashlib,sys,math,warnings
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
W=Path(__file__).resolve().parent;inp=W/'FA-SpecialGeneralClassCapacity-13.json'
data=json.loads(inp.read_text())['rows'];assert len(data)==13

class Model:
 def __init__(self):
  self.cost=[];self.ub=[];self.rows=[];self.lo=[];self.hi=[]
 def var(self,cost=0,ub=1):
  i=len(self.cost);self.cost.append(cost);self.ub.append(ub);return i
 def row(self,coeff,lo=-np.inf,hi=np.inf):
  v={}
  for j,k in coeff:
   v[j]=v.get(j,0)+k
  self.rows.append({j:k for j,k in v.items() if k});self.lo.append(lo);self.hi.append(hi)
 def run(self,secs):
  ri=[];ci=[];vv=[]
  for i,R in enumerate(self.rows):
   for j,v in R.items():ri.append(i);ci.append(j);vv.append(v)
  A=coo_matrix((vv,(ri,ci)),shape=(len(self.rows),len(self.cost))).tocsc()
  with warnings.catch_warnings():
   warnings.simplefilter('ignore')
   z=milp(np.asarray(self.cost),integrality=np.ones(len(self.cost),dtype=np.int8),
          bounds=Bounds(np.zeros(len(self.cost)),np.asarray(self.ub)),
          constraints=LinearConstraint(A,np.asarray(self.lo),np.asarray(self.hi)),
          options={'time_limit':secs,'threads':1,'mip_rel_gap':0.1})
  if z.x is None:return None,str(z.message)
  x=[int(round(q)) for q in z.x]
  # Integer proof of feasibility of every actual encoded constraint.
  if any(j<0 or j>v for j,v in zip(x,self.ub)):return None,'noninteger/bound candidate'
  for i,R in enumerate(self.rows):
   tot=sum(x[j]*v for j,v in R.items())
   if not self.lo[i]<=tot<=self.hi[i]:return None,'rounded candidate violated exact integer row'
  return x,str(z.message)

def weights(d,p,q):return [p-q+d-1-2*j for j in range(d)]+[d+q-1-2*j for j in range(q)]
def ordinarySlots(d,p,q,col,a):
 k=p-q;out=[]
 for u in range(k):
  ar=[0]*a
  for j in range(min(u,d)):ar[col[j]]+=1
  if u<d:ar[col[u]]+=d-u
  out.append(ar)
 for u in range(q):
  ar=[0]*a
  for j in range(u):ar[col[d+j]]+=1
  ar[col[d+u]]+=d-u;out.append(ar)
 assert len(out)==p and all(sum(v)==d for v in out)
 assert [sum(v[g] for v in out) for g in range(a)]==[sum(w for w,j in zip(weights(d,p,q),col) if j==g) for g in range(a)]
 return out

def packSeats(active,ell,K):
 # Integer anti-sort (exact original), followed only if necessary by
 # bounded per-receiver injection assignment on the same literal weights.
 load=[0]*ell;ans={}
 for z,w in sorted(active,key=lambda v:(-max(v[1]),v[0])):
  order=sorted(range(ell),key=lambda j:(load[j],j));pidx=sorted(range(len(w)),key=lambda j:(-w[j],j));ass=[None]*len(w)
  for j,t in zip(pidx,order):ass[j]=t;load[t]+=w[j]
  ans[z]=ass
 if all(v<=K for v in load):return ans,load
 m=Model();V={};inSeat=[[] for _ in range(ell)]
 for z,w in active:
  for u,wgt in enumerate(w):
   opts=[]
   for t in range(ell):
    j=m.var();V[z,u,t]=j;opts.append((j,1));inSeat[t].append((j,wgt))
   m.row(opts,1,1)
  for t in range(ell):m.row([(V[z,u,t],1) for u in range(len(w))],hi=1)
 for v in inSeat:m.row(v,hi=K)
 x,_=m.run(0.4)
 if x is None:return None
 ans={};load=[0]*ell
 for z,w in active:
  v=[next(t for t in range(ell) if x[V[z,u,t]]) for u in range(len(w))]
  assert len(set(v))==len(v)
  ans[z]=v
  for t,wgt in zip(v,w):load[t]+=wgt
 assert all(v<=K for v in load)
 return ans,load

def solve(row,strict):
 a,b,c,r=row['key'];M=[(i+1)*r//a-i*r//a for i in range(a)];d=[M[i]+M[(i+1)%a]-b for i in range(a)];K=[b-v for v in M];ell=[c-M[g]-M[g-1] for g in range(a)];N=[r-M[g]-M[g-1] for g in range(a)];X=[K[g]*ell[g]-N[g] for g in range(a)]
 specs={i['owner']:i['groups'] for i in row['plans']}
 G=[]
 for i in range(a):
  f=(i+1)%a;sp=specs.get(i,[])
  rem=M[i]-sum(p for p,w,cl,gs in sp)
  for p,w,cl,gs in sp:G.append(dict(owner=i,p=p,kind='special',d=d[i],classes=cl,W=w,allowed=gs))
  if d[i]==0 or rem<d[i]+1:
   if rem:G.append(dict(owner=i,p=rem,kind='unused',d=d[i]))
   continue
  # Use the maximal allowed ordinary group size, with exact partition if
  # no single group fits. All actual q alternatives retained in MILP.
  maxlen=max(ell[g] for g in range(a) if g not in(i,f))
  n=math.ceil(rem/maxlen)
  if rem<n*(d[i]+1):return None,'ordinary remainder fit'
  lend=[rem//n+(j<rem%n) for j in range(n)]
  for p in lend:
   gs=[g for g in range(a) if g not in(i,f) and p<=ell[g] and d[i]+1<=K[g]]
   if not gs:return None,'ordinary group has no actual recipient'
   G.append(dict(owner=i,p=p,kind='ordinary',d=d[i],allowed=gs))
 m=Model();sent=[[] for _ in range(a)];reserve=[[] for _ in range(a)]
 Astar=[m.var(cost=.001,ub=K[g]) for g in range(a)] if strict else None
 decision={}
 for t,G0 in enumerate(G):
  p=G0['p'];dd=G0['d']
  if G0['kind']=='unused':continue
  if G0['kind']=='special':
   # Actual ordered velocity classes; earlier class chooses both
   # orientations for every later class. Never independent pair colors.
   i=G0['owner'];f=(i+1)%a;cl=G0['classes'];assert sum(cl)==p
   gs=[g for g in range(a) if g not in (i,f) and p<=ell[g] and K[g]>0]
   if not gs:return None,'special group has no fitting recipient'
   suff=[sum(cl[j+1:]) for j in range(len(cl))]
   ys={g:m.var(cost=p) for g in gs};xs=[]
   for j,n in enumerate(cl[:-1]):
    opts={g:m.var() for g in gs};xs.append(opts)
    m.row([(x,1) for x in opts.values()],1,1)
    for g,x in opts.items():
     m.row([(x,1),(ys[g],-1)],hi=0)
     sent[g].append((x,2*n*suff[j]))
   for g,y in ys.items():
    reserve[g].append((y,p))
    m.row([(y,1)]+[(opts[g],-1) for opts in xs],hi=0)
    for j in range(len(cl)):
     arms=[(xs[k][g],cl[k]) for k in range(j)]
     if j<len(cl)-1:arms.append((xs[j][g],suff[j]))
     m.row(arms,hi=K[g]-1)
     if strict:m.row(arms+[(Astar[g],-1)],hi=0)
   decision[t]=('special',(xs,gs))
  else:
   ys={g:m.var(cost=p) for g in G0['allowed']};variants={}
   for g,j in ys.items():
    reserve[g].append((j,p))
    if strict:m.row([(Astar[g],1),(j,-dd)],lo=0)
   for q in range(min(dd,p-dd-1)+1):
    v=m.var();ww=weights(dd,p,q);assert sum(ww)==dd*p
    items=[]
    for wgt in ww:
     opts={}
     for g,y in ys.items():
      u=m.var();opts[g]=u;sent[g].append((u,wgt));m.row([(u,1),(y,-1)],hi=0)
     m.row([(u,1) for u in opts.values()]+[(v,-1)],0,0);items.append(opts)
    variants[q]=(v,items)
   m.row([(v,1) for v,its in variants.values()],1,1)
   # If active, at least one actual weight has that recipient.
   for g,y in ys.items():m.row([(y,1)]+[(opt[g],-1) for v,its in variants.values() for opt in its],hi=0)
   decision[t]=('ordinary',variants)
 for g in range(a):
  m.row(sent[g],lo=max(0,X[g]))
  coeff=sent[g]+reserve[g]
  if strict:coeff=coeff+[(Astar[g],ell[g]-1)]
  m.row(coeff,hi=K[g]*ell[g])
 z,msg=m.run(1.5)
 if z is None:return None,msg
 # Exact mathematical replay independent from encoded MILP rows.
 extra=[0]*a;active=[[] for _ in range(a)];groups=[];received=[0]*a;res=[0]*a
 for t,H in enumerate(G):
  i=H['owner'];f=(i+1)%a;p=H['p'];dd=H['d']
  if H['kind']=='unused':
   groups.append(H);continue
  mode,opts=decision[t]
  if mode=='special':
   xs,gs=opts;cl=H['classes'];assert sum(cl)==p and len(cl)>=2 and all(p-v>=dd for v in cl)
   col=[next(g for g,j in opt.items() if z[j]) for opt in xs]
   # Last class never determines a cross-class leading color.
   col.append(next(g for g in range(a) if g not in (i,f)))
   assert all(g not in(i,f) for g in col)
   suff=[sum(cl[j+1:]) for j in range(len(cl))];slots=[]
   for j,n in enumerate(cl):
    ar=[0]*a
    for k in range(j):ar[col[k]]+=cl[k]
    ar[col[j]]+=suff[j]
    assert sum(ar)==p-n
    slots.extend([ar[:]]*n)
   assert len(slots)==p
   totals=[sum(v[g] for v in slots) for g in range(a)]
   assert totals==[2*sum(n*suf for n,suf,dest in zip(cl,suff,col) if dest==g) for g in range(a)]
   W0=sum(totals)-dd*p
   assert W0==H['W'] and W0==p*(p-dd)-sum(n*n for n in cl)
   extra[f]+=W0
   for g,mass in enumerate(totals):
    if not mass:continue
    ww=[1+v[g] for v in slots]
    assert p<=ell[g] and max(ww)<=K[g]
    active[g].append((t,ww));received[g]+=mass;res[g]+=p
   groups.append(dict(owner=i,kind=mode,p=p,d=dd,classes=cl,W=W0,classColors=col))
  else:
   q=next(q for q,(v,_) in opts.items() if z[v]);_,its=opts[q]
   col=[next(g for g,u in v.items() if z[u]) for v in its]
   assert p-q>=dd+1 and q<=dd and all(g not in(i,f) for g in col)
   slots=ordinarySlots(dd,p,q,col,a)
   for g in set(col):
    w=[1+v[g] for v in slots]
    assert max(w)>1 and p<=ell[g]
    received[g]+=sum(v-1 for v in w);res[g]+=p;active[g].append((t,w))
   groups.append(dict(owner=i,kind=mode,p=p,k=p-q,q=q,d=dd,color=col))
 assert all(sum(z['p'] for z in groups if z['owner']==i)==M[i] for i in range(a))
 assert all(0<=extra[g]<=max(0,-X[g]) and received[g]>=max(0,X[g]) and res[g]+received[g]<=K[g]*ell[g] for g in range(a))
 seats=[]
 for g in range(a):
  rps=packSeats(active[g],ell[g],K[g])
  if rps is None:return None,'aggregate allocation, exact seat packing unverified'
  ass,load=rps
  assert len(load)==ell[g] and all(v<=K[g] for v in load)
  assert all(len(set(ass[t]))==len(w) and all(0<=j<ell[g] for j in ass[t]) for t,w in active[g])
  assert sum(load)==res[g]+received[g] and res[g]<=N[g]
  empty=K[g]*ell[g]-sum(load)
  assert 0<=empty<=N[g]-res[g]
  seats.append(dict(g=g,assignment=ass,load=load,sent=received[g],reserved=res[g],empty=empty))
 lost=sum(z['p']*z['d'] for z in groups if z['kind']=='unused')
 assert sum(received)==sum(v*w for v,w in zip(d,M))+sum(extra)-lost
 return dict(key=row['key'],mode='conservative' if strict else 'direct',groups=groups,seats=seats,extra=extra,lost=lost,M=M,d=d,K=K,ell=ell,N=N,X=X),msg

# No automatic solver on import, and no repeat of the already positive
# original one-color row. Run ONLY after explicit parent authorization.
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--run-new-ordered-special-only',action='store_true');ns=ap.parse_args()
 if not ns.run_new_ordered_special_only:raise SystemExit('SOURCE ONLY: parent authorization required for exact 12-row run')
 prior=W/'FA-SpecialGeneralClassPlan13-positive.json'
 paid={tuple(row['key']) for row in json.loads(prior.read_text())};assert len(paid)==1
 pending=[row for row in data if tuple(row['key']) not in paid];assert len(pending)==12
 output={n:W/f'FA-SpecialOrderedClassColors12-{n}.json' for n in ['positive','fails','summary']}
 assert all(not v.exists() for v in output.values()),'immutable output already present'
 out=[];fails=[]
 for row in pending:
  v,msg=solve(row,True)
  if v is None:v,msg=solve(row,False)
  if v is None:fails.append(dict(key=row['key'],status='method not found under bounded ordered special group choices',message=msg))
  else:out.append(v)
  print(row['key'],'positive' if v else 'no accepted integer assignment',msg,flush=True)
 summary=dict(status='arithmetic actual ordered-special plan candidates only; no rank/true FA membership, no negative claim',inputSHA=hashlib.sha256(inp.read_bytes()).hexdigest(),priorPositiveSHA=hashlib.sha256(prior.read_bytes()).hexdigest(),positive=len(out),notFound=len(fails))
 for n,x in [('positive',out),('fails',fails),('summary',summary)]:
  output[n].write_text(json.dumps(x,separators=(',',':'))+'\n')
 print(summary)
