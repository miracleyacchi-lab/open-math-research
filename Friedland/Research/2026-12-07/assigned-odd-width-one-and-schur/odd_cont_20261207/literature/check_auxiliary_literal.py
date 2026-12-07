"""Literal original partial matrices for the new 2h-1 interpolation witness."""
from pathlib import Path
import json
import numpy as np

HERE=Path(__file__).resolve().parent

def rank(matrix,p):
    A=np.array(matrix,dtype=np.int64,copy=True)%p
    row=0
    for col in range(A.shape[1]):
        nz=np.flatnonzero(A[row:,col])
        if not len(nz):continue
        pivot=row+int(nz[0]);A[[row,pivot]]=A[[pivot,row]]
        A[row]=A[row]*pow(int(A[row,col]),-1,p)%p
        coeff=A[row+1:,col].copy()
        A[row+1:]=(A[row+1:]-coeff[:,None]*A[row])%p
        row+=1
        if row==A.shape[0]:break
    return row

def factors(q,h,u,p,seed):
    m=2*q+h; rng=np.random.default_rng(seed)
    full=[];arms=[];basis_resamples=0
    for block in range(q):
        while True:
            X=rng.integers(0,p,(3,3),dtype=np.int64)
            if rank(X,p)==3:break
            basis_resamples+=1
        for j,head in enumerate(((1,0),(0,1),(1,1))):
            y=np.zeros(m,dtype=np.int64);z=y.copy()
            y[2*block:2*block+2]=head;z[2*block:2*block+2]=head
            if j==2:y[2*q]=1;z[2*q]=1  # epsilon=1, actual non-affine tails
            full.append((X[:,j].tolist(),y.tolist(),z.tolist()))
        for j in range(h):
            y=np.zeros(m,dtype=np.int64);z=y.copy()
            y[2*block]=1;z[2*block+1]=1
            y[2*q+j]=1;z[2*q+j]=1
            arms.append((y.tolist(),z.tolist()))
        for j in range(1,h):
            y=np.zeros(m,dtype=np.int64);z=y.copy()
            y[2*block+1]=1;z[2*block]=1
            y[2*q+j]=1;z[2*q+j]=2
            arms.append((y.tolist(),z.tolist()))
    base=q*(2*h-1);assert len(arms)==base and u>=base
    for j in range(u-base):
        y=np.zeros(m,dtype=np.int64);z=y.copy()
        i0,i1=divmod(j%(h*h),h)
        y[2*q+i0]=1;z[2*q+i1]=1
        arms.append((y.tolist(),z.tolist()))
    return full,arms,basis_resamples

def literal(m,full,arms):
    rows=[]
    def radial(y,z):
        for i in range(3):
            v=np.zeros((3,m,m),dtype=np.int64)
            v[i]=np.outer(y,z);rows.append(v.ravel())
    for x,y,z in full:
        radial(y,z)
        for j in range(m):
            v=np.zeros((3,m,m),dtype=np.int64)
            v[:,j,:]=np.outer(x,z);rows.append(v.ravel())
        for k in range(m):
            v=np.zeros((3,m,m),dtype=np.int64)
            v[:,:,k]=np.outer(x,y);rows.append(v.ravel())
    for y,z in arms:radial(y,z)
    return np.asarray(rows,dtype=np.int64)

def main():
    cases=[(1,1,1),(1,1,2),(1,2,3),(1,2,7),
           (2,1,2),(2,1,3),(2,2,6),(2,2,9),(2,2,10),
           (3,2,9),(3,2,13),(2,3,10),(2,3,19),(3,3,24)]
    results=[]
    for p in (1009,1013):
        for index,(q,h,u) in enumerate(cases):
            seed=2026120700+100*p+index
            full,arms,rejections=factors(q,h,u,p,seed)
            m=h+2*q;M=literal(m,full,arms)
            expected=3*m*m-3*max(0,h*h+q*(2*h-1)-u)
            actual=rank(M,p)
            row=dict(q=q,h=h,m=m,u=u,prime=p,seed=seed,
                     rows=M.shape[0],columns=M.shape[1],rank=actual,
                     expected=expected,basis_resamples=rejections,
                     full_factors=full,first_arm_products=arms)
            results.append(row)
            print(json.dumps({k:v for k,v in row.items() if k not in ('full_factors','first_arm_products')}),flush=True)
    (HERE/'auxiliary_literal_results.json').write_text(json.dumps(results,indent=2)+'\n')
    failures=[r for r in results if r['rank']!=r['expected']]
    print('LITERAL_AUXILIARY_CHECKS',len(results),'FAILURES',len(failures),flush=True)
    assert not failures,[(r['q'],r['h'],r['u'],r['prime'],r['rank'],r['expected']) for r in failures]

if __name__=='__main__':main()
