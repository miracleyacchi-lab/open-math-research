#!/usr/bin/env python3
"""Acceptance from actual factors, using left kernels and independent pivots.

No source generator, Schur row data, generic dimension formula, or stored
nullspace is imported. All matrices are reconstructed from the three
literal derivative families. Echelon pivots run from the last column,
while the producer used increasing-column Gauss--Jordan elimination.
"""
from pathlib import Path
import hashlib
import json
import time
import numpy as np

HERE=Path(__file__).resolve().parent

def echelon(A,p):
    E=np.array(A,dtype=np.int64,copy=True)%p;row=0;piv=[]
    for col in range(E.shape[1]-1,-1,-1):
        hit=np.flatnonzero(E[row:,col])
        if not len(hit):continue
        pos=row+int(hit[-1]);E[[row,pos]]=E[[pos,row]]
        E[row,:]=E[row,:]*pow(int(E[row,col]),-1,p)%p
        E[row+1:,:]=(E[row+1:,:]-E[row+1:,col,None]*E[row,:])%p
        piv.append(col);row+=1
        if row==len(E):break
    return E[:row],piv

def nullspace(A,p):
    E,piv=echelon(A,p);free=sorted(set(range(E.shape[1]))-set(piv))
    K=np.zeros((E.shape[1],len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    for i in range(len(piv)-1,-1,-1):K[piv[i],:]=-(E[i,:]@K)%p
    assert not np.any(np.asarray(A,dtype=np.int64)@K%p)
    return K,len(piv)

def derivatives(x,y,z,coords,first=True):
    a=len(x);m=len(y);rows=[]
    if first:
        for i in reversed(range(a)):
            row=np.zeros((a,m,m),dtype=np.int64)
            for j in range(m):
                for l in range(m):row[i,j,l]=int(y[j])*int(z[l])
            rows.append(row.reshape(-1))
    for l in reversed(list(coords)):
        row=np.zeros((a,m,m),dtype=np.int64)
        for i in range(a):
            for j in range(m):row[i,j,l]=int(x[i])*int(y[j])
        rows.append(row.reshape(-1))
    for j in reversed(list(coords)):
        row=np.zeros((a,m,m),dtype=np.int64)
        for i in range(a):
            for l in range(m):row[i,j,l]=int(x[i])*int(z[l])
        rows.append(row.reshape(-1))
    return rows

def inverse(A,p):
    n=len(A);E=np.concatenate([np.array(A,dtype=np.int64)%p,np.eye(n,dtype=np.int64)],axis=1)
    for col in range(n):
        hit=np.flatnonzero(E[col:,col]);assert len(hit)
        pos=col+int(hit[-1]);E[[col,pos]]=E[[pos,col]]
        E[col,:]=E[col,:]*pow(int(E[col,col]),-1,p)%p
        for row in range(n):
            if row!=col:E[row,:]=(E[row,:]-E[row,col]*E[col,:])%p
    I=E[:,n:];assert np.array_equal(np.asarray(A)@I%p,np.eye(n,dtype=np.int64))
    return I

def verify(path,export=False):
    start=time.monotonic();C=json.loads(path.read_text())
    a,m,h,p,q,r,k=[C[v] for v in ('a','m','h','p','q','r','k')]
    assert m==h+2*q and r==a*q+k
    assert r==(a*m*m+a+2*m-3)//(a+2*m-2)
    assert len(C['marks'])==k and len(C['blocks'])==q
    marks=[tuple(np.asarray(v,dtype=np.int64) for v in f) for f in C['marks']]
    core=np.asarray([row for f in reversed(marks) for row in derivatives(*f,range(h))],dtype=np.int64)%p
    K,crank=nullspace(core,p);Z=K.shape[1]
    assert crank==C['core_rank'] and Z==C['core_dimension']
    lm=h+2;ci=[];bi=[]
    for i in range(a):
        for j in range(lm):
            for l in range(lm):
                (ci if j>=2 and l>=2 else bi).append(i*lm*lm+j*lm+l)
    Bdim=len(bi);acc=np.zeros((0,Z),dtype=np.int64);trace=[];ops=[];global_factors=[]
    for b,B in enumerate(C['blocks']):
        X=np.asarray(B['first_basis'],dtype=np.int64);Xi=inverse(X,p)
        T=X@np.diag(B['t'])@Xi%p;S=X@np.diag(B['s'])@Xi%p;ops.append((T,S))
        rows=[]
        for i in reversed(range(a)):
            y=np.asarray([1,B['t'][i],*B['y_tails'][i]],dtype=np.int64)
            z=np.asarray([1,B['s'][i],*B['z_tails'][i]],dtype=np.int64)
            rows.extend(derivatives(X[:,i],y,z,range(lm)))
            gy=np.zeros(m,dtype=np.int64);gz=gy.copy()
            gy[2*b:2*b+2]=y[:2];gz[2*b:2*b+2]=z[:2]
            gy[m-h:]=y[2:];gz[m-h:]=z[2:]
            global_factors.append((X[:,i],gy,gz))
        for x,y,z in reversed(marks):rows.extend(derivatives(x,np.r_[0,0,y],np.r_[0,0,z],range(2),False))
        L=np.asarray(rows,dtype=np.int64)%p
        left,border_rank=nullspace(L[:,bi].T,p)
        assert border_rank==Bdim,(path.name,b,border_rank,Bdim)
        residual=left.T@(L[:,ci]@K%p)%p
        acc,piv=echelon(np.concatenate([acc,residual],axis=0),p);trace.append(len(piv))
    assert trace==C['rank_trace'] and len(acc)==Z
    pair_count=0
    for b in range(q):
        for c in range(q):
            if b==c:continue
            T=ops[b][0];S=ops[c][1]
            _,piv=echelon((T@S-S@T)%p,p)
            assert len(piv)==a,(path.name,b,c,'singular cross-head')
            pair_count+=1
    for x,y,z in marks:
        gy=np.zeros(m,dtype=np.int64);gz=gy.copy();gy[m-h:]=y;gz[m-h:]=z
        global_factors.append((x,gy,gz))
    assert len(global_factors)==r
    if export:
        txt=f'{a} {m} {r} {p}\n'+''.join(' '.join(str(int(v)) for f in pt for v in f)+'\n' for pt in global_factors)
        (HERE/'exports').mkdir(exist_ok=True)
        (HERE/'exports'/f'a{a}_m{m}_p{p}.txt').write_text(txt)
    answer=dict(a=a,m=m,h=h,r=r,p=p,k=k,q=q,core_dimension=Z,
                core_rank=crank,border_rank=Bdim,stack_rank=len(acc),rank_trace=trace,
                ordered_cross_heads=pair_count,all_cross_heads_full_at_primary_prime=True,
                certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                seconds=round(time.monotonic()-start,3))
    print('INDEPENDENT_PASS',json.dumps(answer),flush=True)
    return answer

def main():
    paths=sorted((HERE/'certificates').glob('a11_m*_p1009.json'),key=lambda p:json.loads(p.read_text())['m'])
    assert len(paths)==14
    rows=[verify(p,export=json.loads(p.read_text())['m'] in (11,12,15)) for p in paths]
    (HERE/'independent_results.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('ALL_INDEPENDENT_PASS',len(rows),'blocks',sum(v['q'] for v in rows),
          'ordered_cross_heads',sum(v['ordered_cross_heads'] for v in rows),flush=True)

if __name__=='__main__':main()
