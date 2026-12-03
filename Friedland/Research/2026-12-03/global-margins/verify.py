"""Exact coefficient checks for logarithmic Jacobian. No external network.
Integer determinants use Bareiss. GF(p) is only used for searching independent
sets and independent regression; proof of the coefficient identity is in notes.
"""
import argparse, itertools as it, math, random, json
from pathlib import Path
import numpy as np
from collections import deque
P=1009

def incidence(shape):
    a,b,c=shape; E=list(it.product(*map(range,shape)))
    # remove two anchor rows; the omitted incidence rows are row-sum relations
    D=np.zeros((a+b+c-2,len(E)),dtype=np.int64)
    for e,(i,j,k) in enumerate(E):
        D[i,e]=1
        if j: D[a+j-1,e]=1
        if k: D[a+b-2+k,e]=1
    return E,D

def rref_aug(A,p=P):
    A=np.array(A,dtype=np.int64,copy=True)%p; m,n=A.shape; i=0;piv=[]
    for j in range(n):
        q=np.flatnonzero(A[i:,j])
        if not len(q):continue
        q=i+int(q[0]);A[[i,q]]=A[[q,i]];A[i]=A[i]*pow(int(A[i,j]),-1,p)%p
        v=A[:,j].copy();v[i]=0;A=(A-v[:,None]*A[i])%p
        piv.append(j);i+=1
        if i==m:break
    return A,piv

def rank(A,p=P):return len(rref_aug(A,p)[1])

def determinant(A):
    A=[list(map(int,row)) for row in A];n=len(A)
    if n==0:return 1
    assert all(len(row)==n for row in A)
    sign=1;prev=1
    for k in range(n-1):
        j=next((j for j in range(k,n) if A[j][k]),None)
        if j is None:return 0
        if j!=k:A[j],A[k]=A[k],A[j];sign=-sign
        p=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=A[i][j]*p-A[i][k]*A[k][j];q,r=divmod(v,prev);assert r==0;A[i][j]=q
            A[i][k]=0
        prev=p
    return sign*A[-1][-1]

def partition(D,r,seed=0):
    # unweighted matroid-union augmenting path, truncated to balanced capacities.
    n=D.shape[1];rng=random.Random(seed);order=list(range(n));rng.shuffle(order)
    bins=[[] for _ in range(r)]; cap=[n//r+(g<n%r) for g in range(r)]
    for e in order:
        # For every color compute a linear solver in one row reduction.
        sol=[]
        for g,B in enumerate(bins):
            mat=np.concatenate([D[:,B],D],axis=1);R,pivs=rref_aug(mat)
            assert pivs[:len(B)]==list(range(len(B)))
            sol.append((R[:len(B),len(B):],np.any(R[len(B):,len(B):]!=0,axis=0)))
        parent={e:None};queue=deque([e]);sink=None
        while queue and sink is None:
            x=queue.popleft()
            for g,B in enumerate(bins):
                if x in B:continue
                coeff,out=sol[g]
                if out[x] and len(B)<cap[g]:sink=(x,g);break
                can=B if out[x] else [f for i,f in enumerate(B) if coeff[i,x]]
                for f in can:
                    if f not in parent:parent[f]=(x,g);queue.append(f)
        if sink is None:raise RuntimeError('no augmenting path')
        x,g=sink;bins[g].append(x)
        while parent[x] is not None:
            old,g=parent[x];bins[g].remove(x);bins[g].append(old);x=old
        assert all(len(B)<=cap[g] and rank(D[:,B])==len(B) for g,B in enumerate(bins))
    bins=list(map(sorted,bins));assert sorted(sum(bins,[]))==list(range(n));return bins

def margins(E,shape,B):
    z=[[0]*d for d in shape]
    for i in B:
        for k,j in enumerate(E[i]):z[k][j]+=1
    return tuple(tuple(a) for a in z)

def subsets_for_margin(E,shape,margin,allowed=None):
    a,b,c=shape;aa,bb,cc=map(list,margin); Eidx={x:i for i,x in enumerate(E)}
    allow=set(range(len(E))) if allowed is None else allowed
    # generate allowed subsets row by row, tracking other two marginals.
    def rec(i,cols,bs,cs):
        if i==a:
            if not any(bs) and not any(cs): yield tuple(cols)
            return
        choices=[(j,k,Eidx[i,j,k]) for j in range(b) if bs[j]>0 for k in range(c) if cs[k]>0 and Eidx[i,j,k] in allow]
        for group in it.combinations(choices,aa[i]):
            nb=bs.copy();nc=cs.copy()
            for j,k,e in group:nb[j]-=1;nc[k]-=1
            if min(nb+nc)<0:continue
            if max(nb,default=0)>(a-i-1)*c or max(nc,default=0)>(a-i-1)*b:continue
            yield from rec(i+1,cols+[e for j,k,e in group],nb,nc)
    yield from rec(0,[],bb,cc)

def sign_order(xs):
    return -1 if sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])%2 else 1

def rows_for(D,bins):
    return [rref_aug(D[:,B].T)[1] for B in bins]

def coefficient(shape,bins,limit=100000,verbose=False):
    E,D=incidence(shape);rows=rows_for(D,bins);ms=[margins(E,shape,B) for B in bins]
    # build only nonzero minors. cap enumeration, fail closed.
    opts=[]; examined=0
    for g,m in enumerate(ms):
        cur=[]
        for B in subsets_for_margin(E,shape,m):
            examined+=1
            if examined>limit: raise TimeoutError('candidate cap')
            det=determinant(D[np.ix_(rows[g],B)])
            if det:cur.append((sum(1<<i for i in B),B,det))
        opts.append(cur)
    order=sorted(range(len(bins)),key=lambda g:len(opts[g]));chosen=[None]*len(bins);ways=0;value=0;positive=0;negative=0;maxabs=0;visits=0
    def rec(j,mask,prod):
        nonlocal ways,value,positive,negative,maxabs,visits
        visits+=1
        if visits>limit*10:raise TimeoutError('assignment cap')
        if j==len(order):
            ways+=1
            v=prod*sign_order(sum((list(B) for B in chosen),[]));value+=v;positive+=v>0;negative+=v<0;maxabs=max(maxabs,abs(v));return
        g=order[j]
        for s,B,d in opts[g]:
            if s&mask==0:chosen[g]=B;rec(j+1,mask|s,prod*d)
    rec(0,0,1)
    return dict(shape=shape,rows=rows,bins=bins,margins=ms,candidates=[len(a) for a in opts],enumerated=examined,ways=ways,positive=positive,negative=negative,coefficient=value,maxabs=maxabs,visits=visits)

def structured_matrix(shape,r,prime,seed):
    E,D=incidence(shape);rng=np.random.default_rng(seed);X=[rng.integers(1,prime,size=(r,d),dtype=np.int64) for d in shape];idx=np.array(E)
    blocks=[]
    for g in range(r):
        weights=X[0][g,idx[:,0]]*X[1][g,idx[:,1]]%prime*X[2][g,idx[:,2]]%prime
        blocks.append(D*weights)
    return np.vstack(blocks)%prime

def exact_small():
    data=[]
    for shape in [(2,2,2),(2,2,3),(2,3,3),(3,3,3)]:
        E,D=incidence(shape);r=math.ceil(len(E)/D.shape[0]);
        for seed in range(4):
            bins=partition(D,r,seed);q=coefficient(shape,bins)
            print('COEFFICIENT',shape,seed,'rank sizes',list(map(len,bins)),'candidates',q['candidates'],'signed ways',q['positive'],q['negative'],'value',q['coefficient'],flush=True)
            data.append(q)
    Path(__file__).with_name('coefficient_witnesses.json').write_text(json.dumps(data,indent=1))

def general():
    for shape in [(3,3,3),(3,5,5),(4,4,4),(4,4,6),(4,5,6),(5,6,6),(5,8,9),(7,8,9)]:
        E,D=incidence(shape);r=math.ceil(len(E)/D.shape[0]);bins=partition(D,r,19)
        assert all(determinant(D[np.ix_(R,B)])!=0 for R,B in zip(rows_for(D,bins),bins))
        results=[rank(structured_matrix(shape,r,p,99),p) for p in (1009,1013)]
        print('PARTITION',shape,'r',r,'N',len(E),'independent partition',list(map(len,bins)),'structured ranks',results,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['coeff','general']);args=ap.parse_args();{'coeff':exact_small,'general':general}[args.mode]()
