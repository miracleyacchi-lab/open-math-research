#!/usr/bin/env python3
"""Check every cross-head commutator for the SAME exported integer factors.

The primary prime is 1009. If it makes a commutator singular, a nonzero
determinant at another prime proves rational invertibility for these same
integer factors. This is a check of small matrices, not a new factor search.
"""
from pathlib import Path
import json
import numpy as np
from verify_seeds import rref

HERE=Path(__file__).resolve().parent

def determinant(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p;n=len(A);d=1
    for j in range(n):
        use=np.flatnonzero(A[j:,j])
        if not len(use):return 0
        i=j+int(use[0])
        if i!=j:A[[j,i]]=A[[i,j]];d=-d
        value=int(A[j,j]);d=d*value%p
        A[j,j:]=A[j,j:]*pow(value,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
    return int(d%p)

def operators(B,p):
    X=np.array(B['first_basis'],dtype=np.int64)%p;n=len(X)
    dx=determinant(X,p)
    if dx==0:return None
    E,piv=rref(np.concatenate((X,np.eye(n,dtype=np.int64)),axis=1),p,n)
    assert len(piv)==n
    inv=E[:,n:];assert np.array_equal(X@inv%p,np.eye(n,dtype=np.int64))
    T=(X*np.array(B['t'],dtype=np.int64)[None,:])%p
    S=(X*np.array(B['s'],dtype=np.int64)[None,:])%p
    return T@inv%p,S@inv%p,dx

def main():
    result=[];total=0;fallback=0
    for path in sorted((HERE/'certificates').glob('a*_p1009.json')):
        C=json.loads(path.read_text());blocks=C['blocks'];q=len(blocks)
        ops={p:[operators(B,p) for B in blocks] for p in [1009,1013,1000003]}
        records=[]
        for b in range(q):
            for c in range(q):
                if b==c:continue
                attempts=[];success=None
                for p in [1009,1013,1000003]:
                    if ops[p][b] is None or ops[p][c] is None:
                        attempts.append(dict(prime=p,basis_invertible=False));continue
                    T=ops[p][b][0];S=ops[p][c][1]
                    d=determinant((T@S-S@T)%p,p)
                    attempts.append(dict(prime=p,basis_invertible=True,determinant=d))
                    if d:
                        success=p;break
                records.append(dict(first_block=b,second_block=c,attempts=attempts,certificate_prime=success))
                total+=1
                if success!=1009:fallback+=1
                assert success is not None,('no rational certificate',path.name,b,c)
        entry=dict(certificate=path.name,a=C['a'],m=C['m'],r=C['r'],q=q,
                   ordered_pairs=q*(q-1),primary_prime=1009,
                   primary_nonzero=sum(v['certificate_prime']==1009 for v in records),
                   fallback_nonzero=sum(v['certificate_prime']!=1009 for v in records),
                   same_integer_factors=True,records=records)
        result.append(entry)
        print('CROSS_HEAD_PASS',json.dumps({key:value for key,value in entry.items() if key!='records'},sort_keys=True),flush=True)
    assert len(result)==5
    (HERE/'cross_head_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print('ALL_SAME_FACTOR_CROSS_HEADS_PASS',len(result),'ordered_pairs',total,'fallback_primes',fallback,flush=True)

if __name__=='__main__':main()
