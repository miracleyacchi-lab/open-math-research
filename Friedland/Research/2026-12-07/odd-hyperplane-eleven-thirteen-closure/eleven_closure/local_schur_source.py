#!/usr/bin/env python3
"""Five remaining a=9 critical seeds: exact original local equations.

The rref/kernel/literal_rows methods are copied from ../verify_schur.py.
Unlike that exploratory verifier, this accepts arbitrary (a,m,h,r), computes
the actual marked core kernel without a dimension formula, and saves all
factors and full Schur-reduction data. No dense global Jacobian is formed.
Cross-head reconstruction uses the proved common-parameter commutator lemma.
"""
from pathlib import Path
import argparse
import hashlib
import json
import time
import numpy as np

HERE = Path(__file__).resolve().parent
OUT = HERE / 'certificates'
CASES = [(9,12,4,42),(9,15,5,55),(9,18,4,68),(9,28,4,112),(9,41,5,170)]

def rref(M,p,limit=None):
    M=np.array(M,dtype=np.int64,copy=True)%p
    piv=[];row=0
    for col in range(M.shape[1] if limit is None else limit):
        ix=np.flatnonzero(M[row:,col])
        if not len(ix):continue
        pos=row+int(ix[0]);M[[row,pos]]=M[[pos,row]]
        M[row,col:]=M[row,col:]*pow(int(M[row,col]),-1,p)%p
        use=np.flatnonzero(M[:,col]);use=use[use!=row]
        if len(use):M[use,col:]=(M[use,col:]-M[use,col,None]*M[row,col:])%p
        piv.append(col);row+=1
        if row==len(M):break
    return M,piv

def kernel(M,p):
    R,piv=rref(M,p);free=[j for j in range(M.shape[1]) if j not in piv]
    K=np.zeros((M.shape[1],len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    if piv:K[piv,:]=-R[:len(piv),free]%p
    assert not np.any((M@K)%p)
    return K,free,piv

def literal_rows(x,y,z,a,m,first=True,coords=None):
    rows=[]
    if first:
        yz=np.outer(y,z).reshape(-1)
        for i in range(a):
            row=np.zeros((a,m*m),dtype=np.int64);row[i]=yz;rows.append(row.reshape(-1))
    if coords is not None:
        for j in coords:
            row=np.zeros((a,m,m),dtype=np.int64);row[:,j,:]=np.outer(x,z);rows.append(row.reshape(-1))
        for j in coords:
            row=np.zeros((a,m,m),dtype=np.int64);row[:,:,j]=np.outer(x,y);rows.append(row.reshape(-1))
    return rows

def canonical(value):
    return json.dumps(value,separators=(',',':'),sort_keys=True)+'\n'

def digest_matrix(M):
    return hashlib.sha256(canonical(dict(shape=list(M.shape),data=M.tolist())).encode()).hexdigest()

def invertible(n,p,rng):
    for draw in range(1,1001):
        M=rng.integers(0,p,(n,n),dtype=np.int64)
        if len(rref(M,p)[1])==n:return M,draw
    raise AssertionError('invertible first basis was not found')

def reduce_block(a,h,p,marks,K,block):
    lm=h+2
    X=np.array(block['first_basis'],dtype=np.int64)
    ts=block['t'];ss=block['s']
    Y=np.array(block['y_tails'],dtype=np.int64)
    V=np.array(block['z_tails'],dtype=np.int64)
    points=[(X[:,i],np.concatenate(([1,int(ts[i])],Y[i])),
             np.concatenate(([1,int(ss[i])],V[i]))) for i in range(a)]
    rows=[row for f in points for row in literal_rows(*f,a,lm,True,range(lm))]
    for x,y,z in marks:
        rows.extend(literal_rows(x,np.concatenate(([0,0],y)),np.concatenate(([0,0],z)),
                                 a,lm,False,range(2)))
    R=np.array(rows,dtype=np.int64)%p
    idx=np.arange(a*lm*lm).reshape(a,lm,lm)
    ci=idx[:,2:,2:].reshape(-1)
    mask=np.ones(a*lm*lm,dtype=bool);mask[ci]=False
    bi=np.flatnonzero(mask);L=len(bi)
    M=np.concatenate((R[:,bi],(R[:,ci]@K)%p),axis=1)
    E,piv=rref(M,p,L)
    assert len(piv)==L,('border rank failure',len(piv),L)
    residual=E[L:,L:]
    S,spiv=rref(residual,p);S=S[:len(spiv)]
    data=dict(border_dimension=L,border_rank=len(piv),border_pivots=piv,
              literal_matrix_shape=list(R.shape),literal_matrix_sha256=digest_matrix(R),
              restricted_matrix_shape=list(M.shape),restricted_matrix_sha256=digest_matrix(M),
              border_core_response=E[:L,L:].tolist(),
              residual_rows=residual.tolist(),schur_rows=S.tolist(),schur_pivots=spiv)
    return data,S

def make_global_factors(a,m,h,marks,blocks):
    W=m-h;factors=[]
    for b,B in enumerate(blocks):
        X=np.array(B['first_basis'],dtype=np.int64)
        for i in range(a):
            y=np.zeros(m,dtype=np.int64);z=y.copy()
            y[2*b:2*b+2]=[1,B['t'][i]];z[2*b:2*b+2]=[1,B['s'][i]]
            y[W:]=B['y_tails'][i];z[W:]=B['z_tails'][i]
            factors.append((X[:,i],y,z))
    for x,u,v in marks:
        y=np.zeros(m,dtype=np.int64);z=y.copy();y[W:]=u;z[W:]=v
        factors.append((x,y,z))
    return factors

def one(a,m,h,r,p,trial):
    assert a>=2 and 1<=h<m and (m-h)%2==0
    assert r==(a*m*m+(a+2*m-2)-1)//(a+2*m-2)
    q=(m-h)//2;k=r-a*q
    assert k>=0 and q>=1
    nu=2*h-a+2;gamma=4*k-a*nu
    seed=202612070000+a*1000000+m*1000+p+trial*100000000
    rng=np.random.default_rng(seed)
    marks=[(rng.integers(0,p,a),rng.integers(0,p,h),rng.integers(0,p,h)) for _ in range(k)]
    core=np.array([row for f in marks for row in literal_rows(*f,a,h,True,range(h))],dtype=np.int64)%p
    K,free,cpiv=kernel(core,p);Z=K.shape[1]
    acc=np.zeros((0,Z),dtype=np.int64);trace=[];blocks=[]
    started=time.monotonic()
    for b in range(q):
        X,draws=invertible(a,p,rng)
        B=dict(first_basis=X.tolist(),first_basis_draws=draws,
               t=rng.choice(np.arange(1,p),size=a,replace=False).tolist(),
               s=rng.choice(np.arange(1,p),size=a,replace=False).tolist(),
               y_tails=rng.integers(0,p,(a,h)).tolist(),
               z_tails=rng.integers(0,p,(a,h)).tolist())
        data,S=reduce_block(a,h,p,marks,K,B);B.update(data)
        new,piv=rref(np.concatenate((acc,S),axis=0),p)
        acc=new[:len(piv)];trace.append(len(piv));blocks.append(B)
    assert len(acc)==Z,('stack did not fill',a,m,p,trial,len(acc),Z,trace)
    factors=make_global_factors(a,m,h,marks,blocks)
    assert len(factors)==r
    text=f'{a} {m} {r} {p}\n'+''.join(' '.join(str(int(v)) for f in point for v in f)+'\n' for point in factors)
    name=f'a{a}_m{m}_h{h}_r{r}_p{p}'
    (OUT/(name+'_factors.txt')).write_text(text)
    certificate=dict(schema='actual-local-schur-v1',a=a,m=m,h=h,r=r,p=p,q=q,k=k,
        nu=nu,gamma=gamma,seed=seed,trial=trial,coordinate_marks=False,
        marks=[[v.tolist() for v in f] for f in marks],core_rows=core.tolist(),
        core_rank=len(cpiv),core_pivots=cpiv,core_kernel=K.tolist(),core_free_columns=free,
        core_dimension=Z,blocks=blocks,rank_trace=trace,stack_rref=acc.tolist(),
        stack_rank=len(acc),slack=r*(a+2*m-2)-a*m*m,
        factors_file=name+'_factors.txt',factors_sha256=hashlib.sha256(text.encode()).hexdigest(),
        global_dense_jacobian_computed=False)
    raw=canonical(certificate);(OUT/(name+'.json')).write_text(raw)
    summary={j:certificate[j] for j in ('a','m','h','r','p','q','k','nu','gamma','seed','trial',
                                        'core_rank','core_dimension','stack_rank','rank_trace','slack')}
    summary.update(certificate=name+'.json',sha256=hashlib.sha256(raw.encode()).hexdigest(),
                   factors_file=certificate['factors_file'],factors_sha256=certificate['factors_sha256'],
                   local_blocks=q,border_rank=blocks[0]['border_rank'],
                   seconds=round(time.monotonic()-started,3))
    print('SEED_PASS',json.dumps(summary,sort_keys=True),flush=True)
    return summary

def replay(path):
    C=json.loads(path.read_text());a=C['a'];h=C['h'];p=C['p']
    marks=[tuple(np.array(v,dtype=np.int64) for v in f) for f in C['marks']]
    core=np.array([row for f in marks for row in literal_rows(*f,a,h,True,range(h))],dtype=np.int64)%p
    assert core.tolist()==C['core_rows']
    K,free,piv=kernel(core,p)
    assert K.tolist()==C['core_kernel'] and free==C['core_free_columns'] and piv==C['core_pivots']
    acc=np.zeros((0,K.shape[1]),dtype=np.int64);trace=[]
    for B in C['blocks']:
        data,S=reduce_block(a,h,p,marks,K,B)
        for key,value in data.items():assert value==B[key],('replay mismatch',path.name,key)
        new,piv=rref(np.concatenate((acc,S),axis=0),p);acc=new[:len(piv)];trace.append(len(piv))
    assert trace==C['rank_trace'] and acc.tolist()==C['stack_rref']
    assert len(acc)==C['core_dimension']
    factors=make_global_factors(a,C['m'],h,marks,C['blocks'])
    txt=f"{a} {C['m']} {C['r']} {p}\n"+''.join(' '.join(str(int(v)) for f in point for v in f)+'\n' for point in factors)
    assert txt==(path.parent/C['factors_file']).read_text()
    assert hashlib.sha256(txt.encode()).hexdigest()==C['factors_sha256']
    print('REPLAY_PASS',path.name,'blocks',C['q'],'rank',len(acc),flush=True)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--prime',type=int,default=1009)
    parser.add_argument('--max-trials',type=int,default=8);parser.add_argument('--replay',action='store_true')
    args=parser.parse_args();OUT.mkdir(parents=True,exist_ok=True)
    if args.replay:
        paths=sorted(OUT.glob(f'a*_p{args.prime}.json'))
        for path in paths:replay(path)
        assert len(paths)==len(CASES)
        print('ALL_SAVED_SCHUR_DATA_REPLAY_PASS',len(paths),flush=True);return
    summaries=[];failures=[]
    for a,m,h,r in CASES:
        for trial in range(args.max_trials):
            try:
                summaries.append(one(a,m,h,r,args.prime,trial));break
            except AssertionError as exc:
                failure=dict(a=a,m=m,h=h,r=r,p=args.prime,trial=trial,reason=repr(exc))
                failures.append(failure);print('SEED_RETRY',json.dumps(failure),flush=True)
                (HERE/f'failures_p{args.prime}.json').write_text(json.dumps(failures,indent=2)+'\n')
        else:raise AssertionError(('targeted seed did not pass',a,m))
    (HERE/f'results_p{args.prime}.json').write_text(json.dumps(summaries,indent=2)+'\n')
    (HERE/f'failures_p{args.prime}.json').write_text(json.dumps(failures,indent=2)+'\n')
    print('ALL_FIVE_CRITICAL_SEEDS_PASS',len(summaries),'rank_retries',len(failures),
          'local_blocks',sum(x['q'] for x in summaries),flush=True)

if __name__=='__main__':main()
