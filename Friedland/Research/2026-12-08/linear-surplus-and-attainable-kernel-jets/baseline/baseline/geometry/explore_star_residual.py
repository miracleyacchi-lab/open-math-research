"""Exploratory actual radial/mixed maps on planes meeting the core star.

These finite calculations are diagnostics, not an all-dimensional proof.
All core-tail correction terms are included explicitly.
"""
from pathlib import Path
import importlib.util, json, hashlib
import numpy as np

HERE=Path(__file__).resolve().parent
SRC=HERE/'sources/PREVIOUS_LITERAL_EQUATIONS.py'
if not SRC.is_file():
    SRC=HERE.parents[1]/'continuation/joint/boundary_literal/PREVIOUS_LITERAL_EQUATIONS.py'
assert hashlib.sha1(b'blob '+str(SRC.stat().st_size).encode()+b'\0'+SRC.read_bytes()).hexdigest()=='924759da2370f5cb7aa7b0f077fff1b12762ffb9'
spec=importlib.util.spec_from_file_location('literal_old',SRC);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
P=1000003

def rank(a):return len(old.rref(a,a.shape[1],P)[1])

def null(a):
    rr,piv=old.rref(a,a.shape[1],P);free=[j for j in range(a.shape[1]) if j not in piv]
    k=np.zeros((a.shape[1],len(free)),dtype=np.int64);k[free,np.arange(len(free))]=1
    k[piv,:]=-rr[:len(piv),free]%P
    assert not np.any(a@k%P)
    return k

def actual_map(a, X, ytail, ztail, tensors, nodes):
    h=ytail.shape[1];k=X.shape[0];n=len(tensors)
    reduced_h=np.zeros((4*k,a),dtype=np.int64);reduced_b=np.zeros((4*k,n),dtype=np.int64)
    radial_total=0
    for i in range(a):
        rows=[];rhs=[]
        for jj in range(a):
            if jj==i:continue
            dy=(ytail[jj]-ytail[i])%P;dz=(ztail[jj]-ztail[i])%P
            dt=(nodes[jj]-nodes[i])%P;ds=(nodes[jj]**2-nodes[i]**2)%P
            rows.append(list(dt*dz%P)+list(ds*dy%P)+[dt*ds%P])
            rhs.append([-sum(int(tensors[col][i,b,c])*int(dy[b])*int(dz[c]) for b in range(h) for c in range(h))%P for col in range(n)])
        raw=np.concatenate((np.array(rows,dtype=np.int64),np.array(rhs,dtype=np.int64)),axis=1)
        rr,piv=old.rref(raw,2*h+1,P)
        assert len(piv)==a-1,(a,'radial',i,len(piv));radial_total+=len(piv)
        free=[j for j in range(2*h+1) if j not in piv];assert len(free)==1
        kernel=np.zeros((2*h+1,1),dtype=np.int64);kernel[free,0]=1;kernel[piv,:]=-rr[:len(piv),free]%P
        part=np.zeros((2*h+1,n),dtype=np.int64);part[piv,:]=rr[:len(piv),2*h+1:]
        mix=np.zeros((4*k,2*h+1),dtype=np.int64);corr=np.zeros((4*k,n),dtype=np.int64)
        for mu in range(k):
            x=int(X[mu,i]);mix[4*mu,h-1]=x;mix[4*mu+1,h-1]=x*nodes[i]%P
            mix[4*mu+2,2*h-1]=x;mix[4*mu+3,2*h-1]=x*(nodes[i]**2)%P
            for col,F in enumerate(tensors):
                corr[4*mu+1,col]=x*sum(int(F[i,b,h-1])*int(ytail[i,b]) for b in range(h))%P
                corr[4*mu+3,col]=x*sum(int(F[i,h-1,c])*int(ztail[i,c]) for c in range(h))%P
        reduced_h[:,i:i+1]=mix@kernel%P
        reduced_b=(reduced_b+mix@part+corr)%P
    hom=rank(reduced_h);aug=rank(np.column_stack((reduced_h,reduced_b)))
    return {'homogeneous_rank':hom,'augmented_rank':aug,'residual_rank':aug-hom,'core_plane_dimension':n,'radial_rank':radial_total}

def case(a, family, seed):
    s=(a-1)//2;rho=s-1;j=s%4;k=(3*s+j)//4;gamma=4*k-a
    nodes=list(range(1,a+1));rng=np.random.default_rng(seed)
    X=rng.integers(0,P,(k,a),dtype=np.int64);X[:,-1]=-X[:,:-1].sum(axis=1)%P
    assert not np.any(X.sum(axis=1)%P) and rank(X)==k
    alpha=np.ones(a,dtype=np.int64)
    KX=null(X)
    alp2=next(c for c in KX.T if rank(np.column_stack((alpha,c)))==2)
    if family.startswith('monomial'):
        yp=list(range(s+1,2*s))+[3];zp=list(range(3,s+2))+[1]
        ytail=np.array([[pow(t,d,P) for d in yp] for t in nodes],dtype=np.int64)
        ztail=np.array([[pow(t,d,P) for d in zp] for t in nodes],dtype=np.int64)
        c0=1
    else:
        ytail=rng.integers(0,P,(a,s),dtype=np.int64);ztail=rng.integers(0,P,(a,s),dtype=np.int64);c0=0
    cells=[(alpha,b,c0) for b in range(s)]
    if family.endswith('extra_A'):
        cells.append((alp2,0,c0))
    elif family.endswith('extra_C'):
        cells.append((alpha,0,1 if c0==0 else 2))
    elif family.endswith('reserved_hook'):
        cells=[(alpha,b,c0) for b in range(rho)]+[(alpha,0,1 if c0==0 else 2)]
    tensors=[]
    for al,b,c in cells:
        F=np.zeros((a,s,s),dtype=np.int64);F[:,b,c]=al;tensors.append(F)
    result=actual_map(a,X,ytail,ztail,tensors,nodes)
    return dict(a=a,s=s,rho=rho,gamma=gamma,k=k,family=family,seed=seed,**result)

def main():
    records=[]
    for a in (11,13,15,19,21,23,33,35,37,39):
        for family in ('random_stripe','random_extra_A','random_extra_C','random_reserved_hook','monomial_stripe','monomial_extra_A','monomial_extra_C','monomial_reserved_hook'):
            r=case(a,family,2026120800000+a*100+len(records));records.append(r);print(json.dumps(r),flush=True)
    (HERE/'STAR_RESIDUAL_EXPLORATION.json').write_text(json.dumps({'scope':'Exploratory finite controls only','prime':P,'records':records},indent=2)+'\n')

if __name__=='__main__':main()
