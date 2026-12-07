"""Exact modular verification of the shared-core subset and balanced formulas.
All scalar rows are actual independently sampled rank-one product evaluations.
This tests the local model, not transfer from original pure head/tail variables.
"""
import itertools,json
from pathlib import Path
import numpy as np
from modular import rank,null
OUT=Path(__file__).resolve().parent

def model(a,h,k,P,prime,rng):
    yy=rng.integers(1,prime,size=(k+P,h),dtype=np.int64)
    zz=rng.integers(1,prime,size=(k+P,h),dtype=np.int64)
    xx=rng.integers(1,prime,size=(k,a),dtype=np.int64)
    rad=(yy[:,:,None]*zz[:,None,:]%prime).reshape(k+P,h*h)
    rho=rank(rad,prime);N=null(rad,prime,h*h);U=N.shape[1]
    rows=[]
    for l in range(k):
      for side in (0,1):
       for t in range(h):
        tangent=np.zeros((h,h),dtype=np.int64)
        if side==0:tangent[t]=zz[l]
        else:tangent[:,t]=yy[l]
        im=tangent.ravel()@N%prime
        rows.append(np.kron(xx[l],im)%prime)
    core=np.array(rows,dtype=np.int64).reshape(-1,a*U)
    return xx,yy,zz,N,core,rho

def scalars(a,h,N,C,prime,rng):
    U=N.shape[1];rows=[]
    for j,c in enumerate(C):
      for _ in range(c):
        y=rng.integers(1,prime,size=h,dtype=np.int64)
        z=rng.integers(1,prime,size=h,dtype=np.int64)
        ev=np.outer(y,z).ravel()@N%prime
        row=np.zeros(a*U,dtype=np.int64);row[j*U:(j+1)*U]=ev;rows.append(row)
    return np.array(rows,dtype=np.int64).reshape(-1,a*U)

def projected(core,a,U,prime):
    M={0:0}
    for b in range(1,1<<a):
      cols=[j*U+t for j in range(a) if (b>>j)&1 for t in range(U)]
      M[b]=rank(core[:,cols],prime)
    return M

def matching(A):
    # Support matching; output columns -> rows.
    edges=[np.flatnonzero(A[:,c]).tolist() for c in range(A.shape[1])]
    assigned={}
    def visit(c,seen):
      for r in edges[c]:
        if r in seen:continue
        seen.add(r)
        if r not in assigned or visit(assigned[r],seen):assigned[r]=c;return True
      return False
    for c in range(len(edges)):visit(c,set())
    return {c:r for r,c in assigned.items()}

def main():
    records=[];failures=[];retries=0
    for prime in (1009,1013):
      for h in (2,3,4,5):
       for k in sorted(set([1,min(2,h*h-1),h,min(h+1,h*h-1)])):
        for P in sorted(set([0,max(0,h*h-k-(2*h-2)),max(0,h*h-k-2)])):
         for a in (2,3,4):
          if k+P>=h*h:continue
          seed=20261207+prime+10000*a+100000*h+1000*k+P
          for attempt in range(5):
           rng=np.random.default_rng(seed+attempt*1000000)
           xx,yy,zz,N,K,rho=model(a,h,k,P,prime,rng);U=N.shape[1];M=projected(K,a,U,prime)
           if rho!=k+P:continue
           bycard=[{M[b] for b in M if b.bit_count()==p} for p in range(a+1)]
           if any(len(x)!=1 for x in bycard):continue
           mp=[next(iter(x)) for x in bycard]
           assert all(2*mp[p]>=mp[p-1]+mp[p+1] for p in range(1,a))
           if a>=k and mp[a]!=k*min(U,2*h-2):continue
           cs=sorted(set([0,U//2,max(0,U-(k*(2*h-2)//a)),U]))
           ok=True;local=[]
           for C0 in cs:
             C=[C0]*a;S=scalars(a,h,N,C,prime,rng)
             observed=a*U-rank(np.concatenate([K,S]),prime)
             expected=max(0,a*(U-C0)-mp[a])
             if observed!=expected:ok=False;break
             local.append({'kind':'balanced','a':a,'h':h,'k':k,'P':P,'U':U,'C':C,'M':mp,'observed':observed,'expected':expected,'prime':prime})
           if not ok:continue
           C=[int(rng.integers(U+1)) for _ in range(a)]
           S=scalars(a,h,N,C,prime,rng)
           observed=a*U-rank(np.concatenate([K,S]),prime)
           expected=max(sum(U-C[j] for j in range(a) if (b>>j)&1)-M[b] for b in M)
           J=min(U,2*h-2)
           if a>=k and max(U-c for c in C)<=J:
             assert expected==max(0,sum(U-c for c in C)-k*J)
           if observed!=expected:continue
           local.append({'kind':'unbalanced','a':a,'h':h,'k':k,'P':P,'U':U,'C':C,'M':mp,'observed':observed,'expected':expected,'prime':prime})
           records.extend(local);retries+=attempt;break
          else:failures.append((prime,a,h,k,P))
    print('SHARED_CORE_LOCAL_CHECKS',len(records),'RETRIES',retries,'FAILURES',failures,flush=True)
    assert not failures
    print('BALANCED',sum(r['kind']=='balanced' for r in records),'UNBALANCED',sum(r['kind']=='unbalanced' for r in records),flush=True)
    with open(OUT/'shared_core_results.json','w') as f:json.dump(records,f,sort_keys=True,indent=2)
    for prime in (1009,1013):
      rng=np.random.default_rng(1111+prime)
      xx,yy,zz,N,K,rho=model(3,3,4,0,prime,rng)
      rk=rank(K,prime);mt=matching(K)
      print('HALL_CANCELLATION',prime,'matrix',K.shape,'rank',rk,'structural_rank',len(mt),'radial_rank',rho,flush=True)
      assert rk==14 and len(mt)==15 and rho==4
      witness={'prime':prime,'first_factors':xx.tolist(),'y':yy.tolist(),'z':zz.tolist(),'radial_null_basis':N.tolist(),'core_matrix':K.tolist(),'matrix_rank':rk,'column_to_matched_row':mt}
      with open(OUT/f'hall_counterexample_{prime}.json','w') as f:json.dump(witness,f,sort_keys=True,indent=2)
    print('ALL_SHARED_CORE_LOCAL_CHECKS_PASS',flush=True)
if __name__=='__main__':main()
