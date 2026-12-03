#!/usr/bin/env python3
"""Deterministic witness search and exact finite-field rank validation.
For 7xm x m, r=ceil(7*m*m/(2*m+5)), D=14*m*m+1.
The x,y,z integer coordinates generated here are in [1,100] ⊂ Fin D.
This is an external computation, NOT a Lean kernel proof.
"""
import hashlib
import argparse
import json
import math
import time
from pathlib import Path
import numpy as np
from numba import njit

P = 101

def val(m,t,axis,i):
    key = f'friedland-20261201/7/{m}/{t}/{axis}/{i}'.encode('ascii')
    return 1 + int.from_bytes(hashlib.sha256(key).digest()[:8], 'big') % (P-1)

def factors(m):
    r=(7*m*m+2*m+4)//(2*m+5)
    x=np.fromiter((val(m,t,'x',i) for t in range(r) for i in range(7)),dtype=np.int64).reshape(r,7)
    y=np.fromiter((val(m,t,'y',j) for t in range(r) for j in range(m)),dtype=np.int64).reshape(r,m)
    z=np.fromiter((val(m,t,'z',k) for t in range(r) for k in range(m)),dtype=np.int64).reshape(r,m)
    return x,y,z

def tangent(m,x,y,z):
    r=len(x); rows=7*m*m
    A=np.zeros((rows,r*(7+2*m)),dtype=np.int64)
    for t in range(r):
        off=t*(7+2*m)
        for i in range(7):
            # u_t(i) variation
            A[i*m*m:(i+1)*m*m,off+i]=np.outer(y[t],z[t]).reshape(-1)%P
        for j in range(m):
            # v_t(j) variation
            ij=np.arange(7)*m*m+j*m
            for i in range(7):
                A[ij[i]:ij[i]+m,off+7+j] = (x[t,i]*z[t])%P
        for k in range(m):
            # w_t(k) variation
            for i in range(7):
                A[i*m*m+k:i*m*m+m*m:m,off+7+m+k]=(x[t,i]*y[t])%P
    return A

def rank_mod_row(A, p=P):
    M=A.copy()
    rows, cols=M.shape
    rank=0
    inv=np.zeros(p,dtype=np.int64)
    for i in range(1,p):inv[i]=pow(i,-1,p)
    for col in range(cols):
        if rank>=rows:break
        inds=np.flatnonzero(M[rank:,col])
        if len(inds)==0:continue
        pivot=rank+int(inds[0])
        if pivot!=rank:M[[rank,pivot],col:]=M[[pivot,rank],col:]
        mul=M[rank+1:,col]*inv[M[rank,col]]%p
        if col+1<cols:
            M[rank+1:,col+1:]=(M[rank+1:,col+1:]-mul[:,None]*M[rank,col+1:])%p
        M[rank+1:,col]=0
        rank+=1
    return rank

@njit(cache=True)
def rank_mod_numba(A,p):
    rows,cols=A.shape
    pivot=0
    inv=np.zeros(p,dtype=np.int64)
    for i in range(1,p):
        for j in range(1,p):
            if i*j%p==1:
                inv[i]=j
                break
    for col in range(cols):
        if pivot==rows:break
        pos=-1
        for i in range(pivot,rows):
            if A[i,col]!=0:
                pos=i
                break
        if pos<0:continue
        if pos!=pivot:
            for k in range(col,cols):
                a=A[pos,k]
                A[pos,k]=A[pivot,k]
                A[pivot,k]=a
        rev=inv[A[pivot,col]]
        for row in range(pivot+1,rows):
            mul=(A[row,col]*rev)%p
            if mul!=0:
                A[row,col]=0
                for k in range(col+1,cols):
                    A[row,k]=(A[row,k]-mul*A[pivot,k])%p
        pivot+=1
    return pivot

def verify_entries_independent(m,x,y,z,A):
    # Independent index formula, without broadcasting or tensor matrices.
    colsper=7+2*m
    probes=[]
    for i in range(7):
      for j in range(m):
       for k in range(m):
        row=i*m*m+j*m+k
        for t in range(len(x)):
            off=t*colsper
            probes.append((row,off+i,int(y[t,j]*z[t,k])%P))
            probes.append((row,off+7+j,int(x[t,i]*z[t,k])%P))
            probes.append((row,off+7+m+k,int(x[t,i]*y[t,j])%P))
    return all(A[row,col]==v for row,col,v in probes),len(probes)

def main():
    par=argparse.ArgumentParser()
    par.add_argument('m',nargs='*',type=int,default=[7,8,9,10,11,12])
    args=par.parse_args()
    records=[]
    for m in args.m:
        if m<7:raise ValueError('require m>=7')
        st=time.monotonic()
        x,y,z=factors(m)
        A=tangent(m,x,y,z)
        formula_ok,probe_count=verify_entries_independent(m,x,y,z,A)
        # Important: this is an independent entry-by-entry audit, not rank validation.
        actual=rank_mod_numba(A.copy(),P)
        independent_rank=None
        if m<=12:
            independent_rank=rank_mod_row(A,P)
            assert independent_rank==actual
        target=7*m*m
        rec={"m":m,"r":len(x),"D":2*target+1,"prime":P,"rows":target,"cols":A.shape[1],"rank":int(actual),"independent_numpy_rank":independent_rank,"full":actual==target,"entry_formula_audit":formula_ok,"entry_probes":probe_count,"elapsed_s":round(time.monotonic()-st,2),"factors_sha256":hashlib.sha256(x.astype('<u2').tobytes()+y.astype('<u2').tobytes()+z.astype('<u2').tobytes()).hexdigest()}
        print(json.dumps(rec,sort_keys=True),flush=True)
        records.append(rec)
    if any(not r['full'] or not r['entry_formula_audit'] for r in records):raise SystemExit('CERTIFICATE_CHECK_FAILED')
    print('ALL_TANGENT_MATRICES_FULL_RANK_MOD_101',len(records),flush=True)

if __name__=='__main__':main()
