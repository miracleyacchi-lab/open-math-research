#!/usr/bin/env python3
"""Construct and verify a rational-weight contraction for admissible unary prime paths.
No floating-point arithmetic is used. Requires numpy and scipy for sparse integer operations.
The final row inequalities include all omitted pure h and all mixed h,w.
"""
import hashlib, json
from fractions import Fraction as F
from math import prod
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix

MODULI=(5,7,11,13,17,19)
Q=prod(MODULI); x=F(8351,10000); sigma=F(27,100); s=F(13,50)
D=10**10; HMAX=127; SCALE=1000
RHO_NUM=99; RHO_DEN=100
# Verify x >= 2^(-13/50), no real computation.
assert x**50*2**13>1 and sigma>s and sigma<1

def ceil(a):return (a.numerator+a.denominator-1)//a.denominator

def build():
    vals=np.arange(Q,dtype=np.int64)
    good=vals%5!=0
    for p in MODULI[1:]:good&=(vals%p!=0)&(vals%p!=p-1)
    states=vals[good]
    ids=np.full(Q,-1,dtype=np.int32);ids[states]=np.arange(len(states),dtype=np.int32)
    rows=[];cols=[];weights=[]
    for h in range(1,HMAX+1,2):
        dest=ids[(pow(2,h,Q)*states-1)%Q]
        ix=np.flatnonzero(dest>=0).astype(np.int32)
        rows.append(ix);cols.append(dest[ix]);weights.append(np.full(len(ix),ceil(D*x**h),dtype=np.int64))
    rr=np.concatenate(rows);cc=np.concatenate(cols);ww=np.concatenate(weights)
    A=csr_matrix((ww,(rr,cc)),shape=(len(states),len(states)),dtype=np.int64)
    return states,ids,A,len(rr)

def main():
    states,ids,A,edges=build()
    rowsum=np.asarray(A.sum(axis=1)).ravel(); rmax=int(rowsum.max()); tail=ceil(D*x**(HMAX+2)/(1-x*x))
    u=np.full(len(states),SCALE,dtype=np.int64)
    for it in range(1,601):
        umax=int(u.max());assert (rmax+tail)*umax*RHO_DEN+RHO_NUM*D<2**63
        y=A@u+tail*umax
        # A full pure-path contraction certificate, using exact integers.
        # Iterate a scaled truncated resolvent; use the exact tail during verification.
        if np.all(RHO_DEN*y <= RHO_NUM*D*u):
            break
        # 0.99 resolvent iteration, rounding upwards.
        u=SCALE+(RHO_DEN*y+RHO_NUM*D-1)//(RHO_NUM*D)
    else:raise AssertionError('no verified vector')
    umin=int(u.min());umax=int(u.max());
    # All mixed h>=1,w>=1, ignoring residue constraints and parity.
    # gamma weight lambda*5^(-s) <= lambda.
    lam=F(1,10**8)
    mixed=ceil(D*x/(1-x)*lam/(1-lam))
    assert (rmax+tail+mixed)*umax*200<2**63
    full=y+mixed*umax
    # Use rho=199/200 for the full unary language.
    assert np.all(200*full<=199*D*u)
    # Save exact vector for independent row verification, fixed state order.
    payload=u.astype('<i8').tobytes();Path(__file__).with_name('vector.i64').write_bytes(payload)
    # G = 1+ fK, K = 200 umax/umin, f=x/[(1-x)(1-lambda)]
    f=x/((1-x)*(1-lam));K=F(200*umax,umin);G=1+f*K;D0=4*max(F(1),f)*G
    d=0
    while 2**d<D0:d+=1
    # Inherited skeleton proof: <=2L+12 marks (3 exceptional mod3,
    # 10 exceptional for five moduli 7,11,13,17,19; leaves/branches <=2L-1)
    # maximum 2L+12. Use a looser 2L+14 bound.
    delta=sigma-s;L0=ceil((6*(d+1)/delta)**2)
    # for L>=L0, (2delta/3)*L^(3/2)>=4(d+1)L.
    # Factor 2L+14 <= 2^(2L+14); tail sum geometric, small terms as in prior proof.
    CEXP=(d+1)*(2*L0+14)+L0.bit_length()+4
    out=dict(moduli=MODULI,Q=Q,states=len(states),edges_before_merge=edges,edges_after_merge=int(A.nnz),scale=D,max_height=HMAX,pure_tail_weight=tail,mixed_weight=mixed,iterations=it,min_vector=umin,max_vector=umax,vector_sha256=hashlib.sha256(payload).hexdigest(),pure_rho='99/100',full_rho='199/200',x=str(x),s=str(s),sigma=str(sigma),lambda_weight=str(lam),max_row_sum=rmax,d=d,L0=L0,log2_series_cap=CEXP,marked_bound='2L+14')
    print(json.dumps(out,sort_keys=True,indent=2));
if __name__=='__main__':main()
