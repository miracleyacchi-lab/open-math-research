#!/usr/bin/env python3
"""Exact finite-field replay for the actual LongSecond endpoint (13,22,181).
Writes compact pivot certificates, not Lean proofs."""
import argparse, hashlib, json
from pathlib import Path
import numpy as np

P, A, B, C, R, E, L, F, SEED = 1009, 13, 22, 181, 242, 44, 33, 11, 1

def eliminate(M):
    Z=np.asarray(M,dtype=np.int64).copy() % P
    order=list(range(Z.shape[0])); piv=[]; rows=[]; inverses=[]
    for j in range(Z.shape[1]):
        k=len(piv)
        pivot=np.flatnonzero(Z[k:,j])
        if len(pivot)==0: continue
        i=k+int(pivot[0]); Z[[i,k]]=Z[[k,i]]; order[i],order[k]=order[k],order[i]
        n=pow(int(Z[k,j]),-1,P); inverses.append(n)
        Z[k]=Z[k]*n%P
        column=Z[:,j].copy(); column[k]=0
        Z=(Z-column[:,None]*Z[k])%P
        piv.append(j); rows.append(order[k])
        if len(piv)==Z.shape[0]: break
    assert not np.any(Z[len(piv):])
    assert np.array_equal(Z[:len(piv),piv],np.eye(len(piv),dtype=np.int64))
    return Z,rows,piv,inverses

def kernel(M):
    Z,rows,piv,inv=eliminate(M)
    free=sorted(set(range(M.shape[1]))-set(piv))
    out=np.zeros((M.shape[1],len(free)),dtype=np.int64)
    out[free]=np.eye(len(free),dtype=np.int64)
    out[piv]=-Z[:len(piv),free]%P
    assert not np.any(M@out%P)
    assert np.array_equal(out[free],np.eye(len(free),dtype=np.int64))
    return out, dict(rows=rows,columns=piv,inverses=inv)

def digest(M):
    return hashlib.sha256(np.asarray(M,dtype='<u2').tobytes()).hexdigest()

def arm(cols,x,y):
    Z=cols.reshape(A,B,-1)
    return np.concatenate((np.einsum('ijk,j->ik',Z,y),np.einsum('ijk,i->jk',Z,x)),axis=0)%P

def run():
    assert 4<=A<=B<C<(A-1)*(B-1) and C>L and E==A*B-R and L+6<E<=2*B
    assert L==A+B-2 and F==E-L and R==(A*B*C+L+C-1)//(L+C)
    assert C==min((A-1)*(B-1)-1,R*L//E)
    state=SEED
    samples=[]
    for _ in range(R*(A+B)):
        state=(1664525*state+1013904223)%(2**32); samples.append(state%P)
    X=np.array(samples[:R*A],dtype=np.int64).reshape(R,A)
    Y=np.array(samples[R*A:],dtype=np.int64).reshape(R,B)
    U=np.einsum('ti,tj->tij',X,Y).reshape(R,A*B)%P
    W,radial=kernel(U); assert W.shape==(A*B,E)
    K=[]; slices=[]
    for i in range(C):
        V,proof=kernel(arm(W,X[i],Y[i])); assert V.shape==(E,F)
        K.append(W@V%P); slices.append(proof)
    width=L//F; blocks=[]
    for j,lo in enumerate(range(0,C,width)):
        s=list(range(lo,min(lo+width,C)))
        assert C+j<R
        assert s==[i for i in range(C) if i*F<(j+1)*L and j*L<(i+1)*F]
        D=arm(np.concatenate([K[i] for i in s],axis=1),X[C+j],Y[C+j])
        _,rows,piv,inv=eliminate(D)
        assert len(piv)==len(s)*F
        blocks.append(dict(owner=j,slices=s,rows=rows,columns=piv,inverses=inv))
    return dict(field=P,a=A,b=B,c=C,r=R,e=E,l=L,f=F,seed=SEED,final_state=state,
                x_sha256=digest(X),y_sha256=digest(Y),radial=radial,slices=slices,blocks=blocks,
                basis_sha256=digest(W),slice_bases_sha256=digest(K))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',type=Path);p.add_argument('--compare',type=Path);args=p.parse_args()
    result=run(); data=json.dumps(result,sort_keys=True,separators=(',',':'))+'\n'
    if args.write: args.write.write_text(data)
    if args.compare: assert args.compare.read_text()==data
    print('PASS',result['a'],result['b'],result['c'],result['r'],
          'radial',len(result['radial']['rows']),'slice',len(result['slices']),
          'blocks',len(result['blocks']),'columns',sum(len(x['columns']) for x in result['blocks']))
    print(hashlib.sha256(data.encode()).hexdigest())
