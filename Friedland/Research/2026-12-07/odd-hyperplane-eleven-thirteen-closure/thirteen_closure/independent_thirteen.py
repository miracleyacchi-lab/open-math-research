#!/usr/bin/env python3
"""Independent exact verification from compact actual factors only.

No producer imports, no stored kernel or Schur matrix is trusted.
Builds literal coefficients by Kronecker products, eliminates with reverse
column and last-pivot order, then checks every same-factor cross commutator.
"""
from pathlib import Path
import argparse,hashlib,json
import numpy as np

H=Path(__file__).resolve().parent

def eliminate(A,p,order=None):
    A=np.array(A,dtype=np.int64,copy=True)%p
    n=A.shape[1];row=0;piv=[]
    for col in (range(n-1,-1,-1) if order is None else order):
        ix=np.flatnonzero(A[row:,col])
        if not len(ix):continue
        j=row+int(ix[-1]);A[[row,j]]=A[[j,row]]
        A[row]=A[row]*pow(int(A[row,col]),-1,p)%p
        ix=np.flatnonzero(A[:,col]);ix=ix[ix!=row]
        A[ix]=(A[ix]-A[ix,col,None]*A[row])%p
        piv.append(col);row+=1
        if row==len(A):break
    return A,piv

def nullspace(A,p):
    E,piv=eliminate(A,p);free=[j for j in range(A.shape[1]) if j not in piv]
    K=np.zeros((A.shape[1],len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    K[piv]=-E[:len(piv),free]%p
    assert not np.any(A@K%p)
    return K,len(piv)

def arms(x,y,z,head_only=False):
    a=len(x);m=len(y)
    ix=np.eye(a,dtype=np.int64);iy=np.eye(m,dtype=np.int64)
    out=[]
    if not head_only:
        out.extend(np.kron(t,np.kron(y,z)) for t in ix)
    axes=range(2) if head_only else range(m)
    out.extend(np.kron(x,np.kron(iy[j],z)) for j in axes)
    out.extend(np.kron(x,np.kron(y,iy[j])) for j in axes)
    return out

def det(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p;n=len(A);d=1
    for col in range(n):
        choices=np.flatnonzero(A[col:,col])
        if not len(choices):return 0
        j=col+int(choices[-1])
        if j!=col:A[[col,j]]=A[[j,col]];d=-d
        v=int(A[col,col]);d=d*v%p
        A[col]=A[col]*pow(v,-1,p)%p
        A[col+1:]=(A[col+1:]-A[col+1:,col,None]*A[col])%p
    return int(d%p)

def operators(B,p):
    X=np.array(B['first_basis'],dtype=np.int64)%p;n=len(X)
    if not det(X,p):return None
    E,piv=eliminate(np.concatenate((X,np.eye(n,dtype=np.int64)),axis=1),p,range(n))
    assert len(piv)==n
    inv=E[:,n:]
    return (X*np.array(B['t'])[None,:])@inv%p,(X*np.array(B['s'])[None,:])@inv%p

def audit(path):
    C=json.loads(path.read_text());a,m,h,p=(C[k] for k in ('a','m','h','p'))
    marks=[tuple(np.array(v,dtype=np.int64) for v in f) for f in C['marks']]
    core=np.array([row for f in marks for row in arms(*f)],dtype=np.int64)%p
    K,cr=nullspace(core,p);Z=K.shape[1]
    assert cr==C['core_rank'] and Z==C['core_dimension']
    lm=h+2
    ids=np.arange(a*lm*lm).reshape(a,lm,lm)
    ci=ids[:,2:,2:].reshape(-1)
    border=[int(ids[i,j,l]) for i in range(a) for j in range(lm) for l in range(lm) if j<2 or l<2]
    L=len(border);stack=np.zeros((0,Z),dtype=np.int64);trace=[]
    for bi,B in enumerate(C['blocks']):
        X=np.array(B['first_basis'],dtype=np.int64);rows=[]
        for b in range(a):
            y=np.array([1,B['t'][b]]+B['y_tails'][b],dtype=np.int64)
            z=np.array([1,B['s'][b]]+B['z_tails'][b],dtype=np.int64)
            rows.extend(arms(X[:,b],y,z))
        for x,y,z in marks:
            rows.extend(arms(x,np.concatenate(([0,0],y)),np.concatenate(([0,0],z)),True))
        R=np.array(rows,dtype=np.int64)%p
        A=np.concatenate((R[:,border],R[:,ci]@K%p),axis=1)
        E,piv=eliminate(A,p,range(L-1,-1,-1))
        assert len(piv)==L,(m,bi,len(piv),L)
        S,sp=eliminate(E[L:,L:],p)
        stack,st=eliminate(np.concatenate((stack,S[:len(sp)]),axis=0),p)
        stack=stack[:len(st)];trace.append(len(st))
    assert len(stack)==Z and trace==C['rank_trace']
    primes=[1009,1013,1000003];ops={pp:[operators(B,pp) for B in C['blocks']] for pp in primes}
    cross=[];q=len(C['blocks'])
    for b in range(q):
        for c in range(q):
            if b==c:continue
            for pp in primes:
                if ops[pp][b] is None or ops[pp][c] is None:continue
                T,S=ops[pp][b][0],ops[pp][c][1]
                d=det((T@S-S@T)%pp,pp)
                if d:
                    cross.append([b,c,pp,d]);break
            else:raise AssertionError(('singular cross',m,b,c))
    assert C['r']==a*q+len(marks)
    assert C['r']==(a*m*m+a+2*m-3)//(a+2*m-2)
    result=dict(a=a,m=m,r=C['r'],h=h,q=q,k=len(marks),core_rank=cr,core_dimension=Z,border_rank=L,
                rank_trace=trace,stack_rank=len(stack),ordered_cross_pairs=len(cross),
                cross_primary_nonzero=sum(v[2]==1009 for v in cross),
                cross_fallback_nonzero=sum(v[2]!=1009 for v in cross),cross=cross,
                source=path.name,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    print('INDEPENDENT_A13_PASS',m,'r',C['r'],'core',Z,'blocks',q,'cross',len(cross),'fallback',result['cross_fallback_nonzero'],flush=True)
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--only',type=str);parser.add_argument('--append',action='store_true')
    args=parser.parse_args();chosen=set(map(int,args.only.split(','))) if args.only else None
    out=json.loads((H/'independent_thirteen_results.json').read_text()) if args.append else []
    for path in sorted((H/'compact').glob('a13_m*_p1009.json')):
        m=json.loads(path.read_text())['m']
        if chosen is not None and m not in chosen:continue
        out=[x for x in out if x['m']!=m];out.append(audit(path));out.sort(key=lambda x:x['m'])
        (H/'independent_thirteen_results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('ALL_INDEPENDENT_A13_PASS',len(out),'blocks',sum(x['q'] for x in out),'cross',sum(x['ordered_cross_pairs'] for x in out),flush=True)
