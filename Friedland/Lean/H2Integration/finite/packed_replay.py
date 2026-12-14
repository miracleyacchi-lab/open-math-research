"""Replay the additional base 2^39 certificate equality for the actual inverse products.
Uses the original unmodified factor stream. This script is independent of Lean.
"""
from pathlib import Path
import csv
import numpy as np
import gram
from verify107 import cases,P
B=1<<39
def pack(vals):
    if not len(vals):return 0
    # Pack consecutive groups of eight 39-bit digits as thirty-nine bytes.
    n=len(vals)
    v=np.zeros((n+7)//8*8,dtype=np.uint64)
    v[:n]=vals
    w=v.reshape(-1,8)
    z=np.zeros((len(w),39),np.uint8)
    for i in range(8):
        k,j=divmod(39*i,8)
        a=w[:,i]<<j
        for l in range((39+j+7)//8):
            z[:,k+l]|=(a>>(8*l)).astype(np.uint8)
    return int.from_bytes(z.tobytes(),'little')
def pack_block(vals):
    rows,n=vals.shape
    w=np.zeros((rows,(n+7)//8*8),dtype=np.uint64)
    w[:,:n]=vals
    z=np.zeros((rows,w.shape[1]//8,39),np.uint8)
    for i in range(8):
        k,j=divmod(39*i,8)
        a=w[:,i::8]<<j
        for l in range((39+j+7)//8):
            z[:,:,k+l]|=(a>>(8*l)).astype(np.uint8)
    return z.reshape(rows,-1)
def run():
    if not __debug__:raise ValueError('Assertions required')
    base=Path(__file__).resolve().parent
    seeds={int(r['original_index']) for r in csv.DictReader((base/'pending.csv').open())}
    rows=count=0
    def packed(A):
        nonlocal rows,count
        n=len(A)
        X=gram.inv(A)
        assert n<=2048 and n*P*P<2**52
        assert np.all((A>=0)&(A<P)&(A==np.floor(A)))
        assert np.all((X>=0)&(X<P)&(X==np.floor(X)))
        m=((1<<(39*n))-1)//(B-1)*((1<<29)-1)
        for b in range(0,n,128):
            R=A[b:b+128]@X
            i=np.arange(len(R))
            R[i,b+i]+=P-1
            assert np.all((R>=0)&(R<B)&(R==np.floor(R)))
            assert not np.any(R%P)
            for r,v in zip(R,pack_block(R)):
                z=int.from_bytes(v.tobytes(),'little')
                assert z==P*((z//P)&m)
                rows+=1
            if b==0:
                assert pack(R[0])==sum(int(t)<<(39*i) for i,t in enumerate(R[0]))
        count+=1
        return X
    for n in range(1,120):
        vals=np.arange(n,dtype=np.uint64)*982451653 % B
        v=pack_block(vals[None,:])[0]
        assert pack(vals)==int.from_bytes(v.tobytes(),'little')==sum(int(t)<<(39*i) for i,t in enumerate(vals))
    gram.checked=packed
    for i,c in enumerate(cases()):
        if i not in seeds:continue
        a,m=c['a'],c['m']
        h=gram.specialize(c,{(9,217):1,(13,36):1,(11,441):2}.get((a,m),0))
        print(i,a,m,h,count,rows,flush=True)
    assert count==355 and len(seeds)==90
    print('PACKED_OK',len(seeds),count,rows)
if __name__=='__main__':run()
