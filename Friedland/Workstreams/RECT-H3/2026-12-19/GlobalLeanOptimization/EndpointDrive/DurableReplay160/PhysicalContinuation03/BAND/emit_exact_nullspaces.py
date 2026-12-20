#!/usr/bin/env python3
"""Build proof inputs for BandExactNullspaceRows from the original operations.

Output A,L,N and column permutation for every stage. Integer checks are not
Lean proofs. Input equality to literal coordinates is proved separately.
Accept the archived mode's EOF after the final window (no PASS sentinel).
"""
import hashlib,json,sys
from pathlib import Path
import numpy as np

P=1009
trace,out=map(Path,sys.argv[1:])
data=trace.read_bytes()
stream=iter(data.decode().splitlines())
events=[]
for line in stream:
    tokens=line.split()
    if tokens[0] in ('window','PASS'):
        continue
    tag,stage,label=tokens
    assert tag=='kernel'
    key=(stage,int(label))
    assert all((a['stage'],a['label'])!=key for a in events)
    t,mode,m,n,*entries=next(stream).split()
    m,n=int(m),int(n)
    assert (t,mode)==('mat','input') and len(entries)==m*n
    initial=np.array(entries,dtype=np.int64).reshape(m,n)
    assert (initial>=0).all() and (initial<P).all()
    A=initial.copy()
    U=np.eye(m,dtype=np.int64)
    piv=[]
    for line2 in stream:
        word,*nums=line2.split()
        if word=='mat':
            assert nums[0]=='basis'
            nn,nz=map(int,nums[1:3]); assert n==nn
            N=np.array(nums[3:],dtype=np.int64).reshape(n,nz)
            break
        b,j,i,v=map(int,nums)
        if word=='pivot':
            assert b==len(piv) and b<=i<m and 0<=j<n
            assert not piv or piv[-1]<j
            assert A[i,j]*v%P==1
            assert all(A[k,j]==0 for k in range(b,i))
            piv.append(j)
            A[[b,i],:]=A[[i,b],:]; U[[b,i],:]=U[[i,b],:]
            A[b,:]=v*A[b,:]%P; U[b,:]=v*U[b,:]%P
        else:
            assert word=='elim' and b<i<m and len(piv)==b+1 and piv[b]==j
            assert v==A[i,j] and v!=0
            A[i,:]=(A[i,:]-v*A[b,:])%P
            U[i,:]=(U[i,:]-v*U[b,:])%P
    else:
        raise AssertionError('missing basis output')
    free=[i for i in range(n) if i not in piv]
    r=len(piv)
    assert len(free)==nz and np.array_equal(U@initial%P,A)
    assert (A[r:]==0).all()
    T=A[:r,piv]
    assert np.array_equal(np.tril(T),np.eye(r,dtype=np.int64))
    L=U[:r].copy()
    for i in range(r-1,-1,-1):
        for j in range(i+1,r):
            if T[i,j]!=0:L[i]=(L[i]-T[i,j]*L[j])%P
    assert np.array_equal(L@initial[:,piv]%P,np.eye(r,dtype=np.int64))
    assert (initial@N%P==0).all() and np.array_equal(N[free],np.eye(nz,dtype=np.int64))
    events.append({'stage':stage,'label':int(label),'m':m,'n':n,'pivot':piv,'free':free,
                   'A':initial.tolist(),'L':L.tolist(),'N':N.tolist()})
out.write_text(json.dumps({'trace_sha256':hashlib.sha256(data).hexdigest(),'events':events},separators=(',',':'))+'\n')
assert sum(x['stage']=='pairs' for x in events)==1
print('stages',len(events),'input SHA-256',hashlib.sha256(data).hexdigest())
print('certificate SHA-256',hashlib.sha256(out.read_bytes()).hexdigest())
print('terminal',events[-1]['stage'],events[-1]['label'],'nullity',len(events[-1]['free']))
