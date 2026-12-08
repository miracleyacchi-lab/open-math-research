"""Exact moving-face map and literal Jacobian controls; no rank retries."""
from pathlib import Path
from random import Random
import importlib.util,json,hashlib
import numpy as np

HERE=Path(__file__).resolve().parent
PRIOR=HERE.parents[1]/'full-proof-audit-and-two-arm-reconciliation/independent_check.py'
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest()=='6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5'
spec=importlib.util.spec_from_file_location('lit',PRIOR)
lit=importlib.util.module_from_spec(spec);spec.loader.exec_module(lit)

def reduction(matrix,p):
    a=np.array(matrix,dtype=np.int64)%p
    tr=np.eye(a.shape[0],dtype=np.int64)
    piv=[]
    for c in range(a.shape[1]):
        r=len(piv); nz=np.flatnonzero(a[r:,c])
        if not len(nz): continue
        h=r+int(nz[0]); a[[r,h]]=a[[h,r]];tr[[r,h]]=tr[[h,r]]
        inv=pow(int(a[r,c]),-1,p);a[r]=a[r]*inv%p;tr[r]=tr[r]*inv%p
        coeff=a[:,c].copy();coeff[r]=0
        a=(a-coeff[:,None]*a[r])%p
        tr=(tr-coeff[:,None]*tr[r])%p
        piv.append(c)
        if len(piv)==a.shape[0]:break
    free=[c for c in range(a.shape[1]) if c not in piv]
    ker=np.zeros((a.shape[1],len(free)),dtype=np.int64)
    for j,c in enumerate(free):
        ker[c,j]=1
        ker[piv,j]=-a[:len(piv),c]%p
    return a,tr,piv,ker

def run(A,B,C,r,h,K,p):
    rng=Random(260812+10000*A+100*B+C)
    vec=lambda n:[rng.randrange(1,98) for _ in range(n)]
    old=[(vec(A),vec(B),vec(C)) for _ in range(r)]
    new=[(vec(A),vec(h),vec(C)) for _ in range(K)]
    vel=[vec(h) for _ in range(r)]
    J=lit.tangent_columns(A,B,C,old)
    R,T,piv,Z=reduction(J,p); assert len(piv)==A*B*C
    right=np.zeros((J.shape[1],J.shape[0]),dtype=np.int64);right[piv]=T
    assert not np.any((J@right-np.eye(J.shape[0],dtype=np.int64))%p)
    assert not np.any(J@Z%p)
    oldQ=[]
    for x,y,z in old:
        for j in range(h):
            t=np.zeros((A,h,C),dtype=np.int64);t[:,j,:]=np.outer(x,z);oldQ.append(t.ravel())
    Q=np.concatenate([np.array(oldQ).T,lit.tangent_columns(A,h,C,new)],axis=1)
    _,TQ,pQ,_=reduction(Q,p);L=TQ[len(pQ):]
    assert not np.any(L@Q%p)
    N=[]
    for x,y,z in new:
        for j in range(B):
            t=np.zeros((A,B,C),dtype=np.int64);t[:,j,:]=np.outer(x,z);N.append(t.ravel())
    N=np.array(N,dtype=np.int64).T
    lift=right@N%p
    rows=[]
    derivative_matrices={}
    for count in (0,1,2,3,r):
        D=np.zeros((A*h*C,J.shape[1]),dtype=np.int64)
        for i,(x,y,z) in enumerate(old[:count]):
            f=vel[i]; start=i*(A+B+C)
            for u in range(A):
                t=np.zeros((A,h,C),dtype=np.int64);t[u]=np.outer(f,z);D[:,start+u]=t.ravel()
            for w in range(C):
                t=np.zeros((A,h,C),dtype=np.int64);t[:,:,w]=np.outer(x,f);D[:,start+A+B+w]=t.ravel()
        derivative_matrices[count]=D
        kz=L@(D@Z%p)%p;kn=L@(D@lift%p)%p
        gain=lit.rank(np.concatenate([kz,kn],axis=1),p)
        literal=[]
        for i,(x,y,z) in enumerate(old):literal.append((x,y+(vel[i] if i<count else [0]*h),z))
        literal.extend((x,[0]*B+y,z) for x,y,z in new)
        full=lit.rank(lit.tangent_columns(A,B+h,C,literal),p)
        expected=A*B*C+len(pQ)+gain
        assert full==expected,(count,full,expected)
        rows.append({'moved':count,'gain':gain,'full':full,'ambient':A*(B+h)*C,'capacity':count*(A+C-2)})
    minimum=next(v['moved'] for v in rows if v['full']==v['ambient'])
    expected_minimum={(6,8,6):2,(4,4,4):2,(5,6,5):1}[(A,B,C)]
    assert minimum==expected_minimum
    assert all(v['gain']<=v['capacity'] for v in rows)
    literal2=[]
    for i,(x,y,z) in enumerate(old):literal2.append((x,y+([2*v for v in vel[i]] if i<minimum else [0]*h),z))
    literal2.extend((x,[0]*B+y,z) for x,y,z in new)
    rank2=lit.rank(lit.tangent_columns(A,B+h,C,literal2),p)
    assert rank2==A*(B+h)*C
    # A common shear must contribute exactly zero in the actual quotient.
    shear=np.array([[1+j+3*k for j in range(B)] for k in range(h)],dtype=np.int64)
    gauge=[list(shear@np.array(y,dtype=np.int64)) for x,y,z in old]
    DG=np.zeros_like(derivative_matrices[r])
    for i,(x,y,z) in enumerate(old):
        start=i*(A+B+C); f=gauge[i]
        for u in range(A):
            t=np.zeros((A,h,C),dtype=np.int64);t[u]=np.outer(f,z);DG[:,start+u]=t.ravel()
        for w in range(C):
            t=np.zeros((A,h,C),dtype=np.int64);t[:,:,w]=np.outer(x,f);DG[:,start+A+B+w]=t.ravel()
    assert not np.any(L@(DG@Z%p)%p)
    assert not np.any(L@(DG@lift%p)%p)
    gauge_points=[(x,y+list(map(int,g)),z) for (x,y,z),g in zip(old,gauge)]
    gauge_points.extend((x,[0]*B+y,z) for x,y,z in new)
    gauge_rank=lit.rank(lit.tangent_columns(A,B+h,C,gauge_points),p)
    assert gauge_rank==A*B*C+len(pQ)
    factors_hash=hashlib.sha256(json.dumps({'old':old,'new':new,'velocities':vel},separators=(',',':')).encode()).hexdigest()
    record={'shape':[A,B,C],'r':r,'h':h,'K':K,'prime':p,'old_rank':len(piv),'quotient_rank':len(pQ),'deficit':A*h*C-len(pQ),'rows':rows,'minimum_moved':minimum,'tau2_rank':rank2,'common_shear_rank':gauge_rank,'common_shear_induced_map_zero':True,'integer_factors_sha256':factors_hash}
    print(json.dumps(record),flush=True)
    return record

if __name__=='__main__':
    records=[]
    for shape in [(6,8,6,16,2,2),(4,4,4,7,2,1),(5,6,5,11,2,2)]:
        for p in (1009,1013):records.append(run(*shape,p))
    for i in range(0,len(records),2):assert records[i]['integer_factors_sha256']==records[i+1]['integer_factors_sha256']
    report={'status':'PASS','scope':'three fixed actual moving-face families; exact general rank identity depends on the proof','rank_dependent_retries':0,'same_integer_factors_at_both_primes':True,'checks':records,'full_Friedland_conjecture_proved':False}
    (HERE/'VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
