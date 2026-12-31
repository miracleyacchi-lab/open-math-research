#!/usr/bin/env python3
"""Two exact W13x13 keys only, new relaxed true-pin branch.
No rank, matrix, seed, Lean or proof evaluation. SciPy MILP may return candidate
only; independent plain integer checker is mandatory. No infeasibility claim
from solver statuses. Fixed finite occupancy list, bounded each attempt.
"""
from pathlib import Path
import argparse,collections,itertools,json,time,hashlib,shutil
A=B=13; L=24
CASES={119:57,126:70}
# Frozen scalar occupancy patterns, ordered only by deterministic exact arithmetic
# receiver slack prerequisite. Balance-only 119 rows excluded analytically.
MVAL=(7,8,9,10,11,12)
def counts(total,weighted,vals=MVAL):
 if len(vals)==1:
  if weighted==total*vals[0]:yield (total,)
  return
 for n in range(total+1):
  rem=total-n;w=weighted-n*vals[0]
  if rem*vals[1]<=w<=rem*vals[-1]:
   for rest in counts(rem,w,vals[1:]):yield (n,)+rest
def profiles(mcounts,g,c,r):
 """All local receiver profiles by occupancy counts, exact scalar arithmetic."""
 cnt=list(mcounts);cnt[g]-=1
 mg=MVAL[g];kg=B-mg;global_slack=r*L-(A*B-r)*c
 out=[]
 for fs in itertools.product(*(range(n+1) for n in cnt)):
  T=mg+sum(v*n for v,n in zip(MVAL,fs));ell=c-T
  if ell<4:continue
  for src,delta in [(-1,0)]+[(i,d) for i,v in enumerate(MVAL) if fs[i]<cnt[i] for d in range(1,kg) if kg-d<=B-v and kg<=v]:
   sm=0 if src<0 else MVAL[src];d=delta;avail=r-T-sm;need=kg*ell-(d+1)*sm
   ordinary=A-1-sum(fs)-(src>=0)
   slack=avail-need
   if 0<=need and 0<=slack<=global_slack and ell-sm>=4:
    out.append((fs,src,delta,slack))
 return out
def new_profile(g,pr,c):
 fs,src,d,slack=pr
 M=MVAL[g]
 ell=c-M-sum(n*v for n,v in zip(fs,MVAL))
 sm=0 if src<0 else MVAL[src]
 ordinary=A-1-sum(fs)-(src>=0)
 return ordinary>ell-sm
def prefilter(r,c,exclusion):
 # Only exact occupancy multiplicity solutions for this one case. Bound counts
 # evaluated explicitly; no rank/no iteration over tensor widths/ranks.
 combos=list(counts(A,r));assert len(combos)<=1200
 out=[]
 for cs in combos:
  if list(cs) in exclusion:continue
  pp={g:profiles(cs,g,c,r) for g,n in enumerate(cs) if n}
  if any(not p for p in pp.values()):continue
  if not any(new_profile(g,p,c) for g,ps in pp.items() for p in ps):continue
  mn=sum(cs[g]*min(x[3] for x in pp[g]) for g in pp)
  glob=r*L-(A*B-r)*c
  if mn>glob:continue
  # Feasible local slack only, not a solver certificate.
  out.append((cs,mn,pp))
 # Prefer nonuniform proximity to previous proven patterns, low min slack,
 # smaller number of receiver profiles, diversity; no feasibility inference.
 out.sort(key=lambda x:(x[1],-sum(sum(new_profile(g,p,c) for p in ps)*x[0][g] for g,ps in x[2].items()),sum(x[0][g]*(MVAL[g]*A-r)**2 for g in range(len(MVAL))),x[0]))
 return combos,out
def exact_audit(r,c,M,F,d,sp):
 K=[B-x for x in M];rows=[];new_branch=[]
 assert len(M)==A and sum(M)==r and all(0<x<B for x in M) and max(K)<=min(M)
 for i in range(A):
  assert F[i] and len(F[i])<=4 and len(set(F[i]))==len(F[i]) and i not in F[i]
  fi=sum(K[g]-1 for g in F[i]);assert fi+d[i]+1==M[i]
  assert fi+sum(M[g]+1 for g in F[i])==B*len(F[i])
  if d[i]>0:assert sp[i]!=i and sp[i] not in F[i]
 for g in range(A):
  inc=[i for i in range(A) if g in F[i]];S=[i for i in range(A) if d[i]>0 and sp[i]==g];O=[i for i in range(A) if i!=g and i not in inc and i not in S]
  T=M[g]+sum(M[i] for i in inc);ell=c-T
  sm=sum(M[i] for i in S);di=sum(d[i] for i in S);raw_need=K[g]*ell-(di+1)*sm;need=max(0,raw_need);avail=sum(M[i] for i in O)
  assert len(S)<=1 and T<=c and sm<=ell and need<=avail and raw_need>=0
  assert all(K[g]<=M[i] for i in O)
  # Actual accepted pinned_card only sees ordinary sources in full[i].
  for i in S:assert len(set(O)&set(F[i]))<=ell-sm
  for i in S:
   fi=sum(K[h]-1 for h in F[i])
   assert d[i]+1<=K[g] and max(0,K[g]-d[i]-1)<=fi and K[g]-d[i]<=K[i]
  assert ell-sm>=4
  if len(O)>ell-sm:new_branch.append(g)
  rows.append([g,K[g],T,ell,sm,di,need,avail,avail-need])
 assert new_branch and sum(x[-1] for x in rows)==r*L-(A*B-r)*c
 return dict(r=r,a=A,b=B,c=c,M=M,full=F,d=d,special=sp,rows=rows,global_slack=sum(x[-1] for x in rows),real_relaxed_receivers=new_branch)
def solve(r,c,cs,pp,limit):
 import numpy as np
 from scipy.optimize import milp,LinearConstraint,Bounds
 from scipy.sparse import coo_matrix
 M=[v for v,n in zip(MVAL,cs) for _ in range(n)];K=[B-x for x in M];mx={v:[] for v in MVAL}
 for i,m in enumerate(M):mx[m].append(i)
 var=[]
 def new(tag):
  i=len(var);var.append(tag);return i
 F={(i,g):new(('F',i,g)) for i in range(A) for g in range(A) if i!=g}
 S={(i,g,d):new(('S',i,g,d)) for i in range(A) for g in range(A) if i!=g for d in range(1,K[g]) if K[g]-d<=K[i] and K[g]<=M[i]}
 P={}
 for g in range(A):
  for i,prof in enumerate(pp[MVAL.index(M[g])]):P[g,i]=new(('P',g,i))
 ri=[];ci=[];data=[];lo=[];hi=[]
 def con(terms,l,h):
  j=len(lo);acc=collections.defaultdict(int)
  for i,v in terms:acc[i]+=v
  for i,v in acc.items():
   if v:ri.append(j);ci.append(i);data.append(v)
  lo.append(l);hi.append(h)
 for i in range(A):
  fs=[(k,K[g]-1) for (ii,g),k in F.items() if ii==i]
  ss=[(k,d) for (ii,g,d),k in S.items() if ii==i]
  con(fs+ss,M[i]-1,M[i]-1);con([(k,1) for k,_ in fs],1,4);con([(k,1) for k,_ in ss],0,1)
 for (i,g),k in F.items():
  con([(k,1)]+[(j,1) for (ii,gg,d),j in S.items() if ii==i and gg==g],0,1)
 for g in range(A):
  profs=pp[MVAL.index(M[g])]
  con([(P[g,i],1) for i in range(len(profs))],1,1)
  # Intake by occupancy class, which exactly enforces all receiver constraints.
  for t,v in enumerate(MVAL):
   con([(F[i,g],1) for i in mx[v] if i!=g]+[(P[g,j],-pr[0][t]) for j,pr in enumerate(profs)],0,0)
   for delta in range(1,K[g]):
    con([(S[i,g,delta],1) for i in mx[v] if (i,g,delta) in S]+[(P[g,j],-1) for j,pr in enumerate(profs) if pr[1]==t and pr[2]==delta],0,0)
 # Exactly new model region: at least one receiver uses actually allowed
 # constrained pins where the discarded all-ordinary count would fail.
 fresh=[(idx,1) for (g,j),idx in P.items() if new_profile(MVAL.index(M[g]),pp[MVAL.index(M[g])][j],c)]
 assert fresh
 con(fresh,1,A)
 mat=coo_matrix((data,(ri,ci)),shape=(len(lo),len(var))).tocsc().astype(float)
 # Tiny deterministic cost breaks degeneracy but does not indicate proof.
 cost=np.zeros(len(var))
 # Scipy forwards threads option to HiGHS; exact candidate audit below.
 import warnings
 with warnings.catch_warnings():
  warnings.filterwarnings('ignore',message='Unrecognized options detected')
  t=time.monotonic();res=milp(cost,integrality=np.ones(len(var)),bounds=Bounds(0,1),constraints=LinearConstraint(mat,np.array(lo),np.array(hi)),options={'time_limit':limit,'mip_rel_gap':1.0,'threads':1});elapsed=time.monotonic()-t
 receipt={'occupancy_counts':list(cs),'variables':len(var),'constraints':len(lo),'solver_status':int(res.status),'elapsed_s':elapsed,'message':str(res.message)}
 if res.x is None:return receipt,None
 xx=np.rint(res.x).astype(int)
 if not (np.max(np.abs(xx-res.x))<1e-5 and np.all(xx>=0) and np.all(xx<=1)):return receipt,None
 f=[[] for _ in range(A)];d=[0]*A;sp=[0]*A
 for (i,g),k in F.items():
  if xx[k]:f[i].append(g)
 for (i,g,e),k in S.items():
  if xx[k]:assert d[i]==0;d[i]=e;sp[i]=g
 # Independent exact integer verification is mandatory, not floating solver test.
 try:audit=exact_audit(r,c,M,f,d,sp)
 except AssertionError:
  receipt['exact_audit_failed']=True;return receipt,None
 receipt['exact_scalar_schedule_verified']=True
 return receipt,audit
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--max-patterns-per-key',type=int,default=12,choices=[12]);p.add_argument('--seconds-per-pattern',type=float,default=1.2);p.add_argument('--exclude-json',type=Path);p.add_argument('--authorization',choices=['parent-approved-new-relaxed-pin-only'],required=True);a=p.parse_args()
 assert 0<a.seconds_per_pattern<=1.2
 W=a.output.resolve();R=a.workspace.resolve();assert W.is_relative_to(R) and not W.exists() and shutil.disk_usage(R).free>=1717986918+1024*1024
 prev=json.loads(a.exclude_json.read_text()) if a.exclude_json else {}
 records={'scope':__doc__,'m_values':MVAL,'cases':{},'prior_patterns_excluded':prev,'max_patterns_per_key':a.max_patterns_per_key,'seconds_per_pattern':a.seconds_per_pattern}
 W.mkdir()
 for r,c in CASES.items():
  excluded=prev.get(str(r),[])+([[0,0,11,2,0,0]] if r==119 else [])
  combos,patterns=prefilter(r,c,excluded)
  # Use exact integer profile prune only; retain bounded earliest feasible attempt list.
  todo=patterns[:a.max_patterns_per_key]
  key={'occupancy_pattern_count':len(combos),'local_prerequisite_pass_count':len(patterns),'attempted_pattern_list':[list(cs) for cs,_,_ in todo],'attempts':[],'exact_candidate':None}
  for cs,mn,pp in todo:
   rec,audit=solve(r,c,cs,pp,a.seconds_per_pattern);rec['local_min_slack']=mn;key['attempts'].append(rec);print(r,rec,flush=True)
   if audit is not None:key['exact_candidate']=audit;break
  records['cases'][str(r)]=key
  (W/f'R{r}-SCALAR-RESULT.json').write_text(json.dumps(key,indent=2)+'\n')
 (W/'SCALAR-SEARCH-RECEIPT.json').write_text(json.dumps(records,indent=2)+'\n')
 H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 (W/'SOURCE-SEARCH-RESULT.sha256').write_text(''.join(f'{H(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file()))
 print('SOURCE SCALAR ONLY; no Lean claim',H(W/'SOURCE-SEARCH-RESULT.sha256'),flush=True)
if __name__=='__main__':main()
