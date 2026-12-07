"""Independent high-pivot column replay of the eight published a=10 seeds.
Source factors: xorshift32 specified in assigned-square-parity-bridge/PROOF.md.
"""
import sys
# Use exact prior packed tangent implementations; also implement self-contained
# modular columns so that this file has no nonstandard data dependencies.

def rank2(cols):
    piv={}
    for x in cols:
        while x:
            j=x.bit_length()-1
            if j not in piv:piv[j]=x;break
            x^=piv[j]
    return len(piv)

def rank3(cols):
    piv={}
    for a,b in cols:
        while a|b:
            j=(a|b).bit_length()-1
            if j not in piv:
                if (b>>j)&1:a,b=b,a
                piv[j]=(a,b);break
            c,d=piv[j]
            if (a>>j)&1:c,d=d,c
            a,b=(a&~(c|d))|(c&~(a|b))|(b&d),(b&~(c|d))|(d&~(a|b))|(a&c)
    return len(piv)

def pack(entries,p):
    a=b=0
    for i,v in entries:
        if v==1:a|=1<<i
        elif v==2:b|=1<<i
    return a if p==2 else (a,b)

def shift(x,k,p):return x<<k if p==2 else (x[0]<<k,x[1]<<k)

def run(p,m,seed):
    a=10;r=(a*m*m+a+2*m-3)//(a+2*m-2);state=seed
    def vec(n):
        nonlocal state
        out=[]
        for _ in range(n):
            state=(state^(state<<13))&0xffffffff;state^=state>>17;state=(state^(state<<5))&0xffffffff
            out.append(state>>31 if p==2 else state%3)
        return out
    def cols():
        for _ in range(r):
            x,y,z=vec(a),vec(m),vec(m)
            yz=pack(((j*m+k,v*w%p) for j,v in enumerate(y) for k,w in enumerate(z) if v and w),p)
            for i in range(a):yield shift(yz,i*m*m,p)
            xz=pack(((i*m*m+k,v*w%p) for i,v in enumerate(x) for k,w in enumerate(z) if v and w),p)
            for j in range(m):yield shift(xz,j*m,p)
            xy=pack(((i*m*m+j*m,v*w%p) for i,v in enumerate(x) for j,w in enumerate(y) if v and w),p)
            for k in range(m):yield shift(xy,k,p)
    rr=(rank2 if p==2 else rank3)(cols());assert rr==a*m*m
    return p,a,m,r,seed,rr,state

CASES=[(2,10,20261207,2343260871),(2,11,20261207,1398607339),(3,12,20261207,2077429105),(2,13,20261207,531307622),
       (3,16,20261207,3035921906),(2,17,20261208,839811056),(3,23,20261207,602543037),(3,24,20261207,1859448130)]
if __name__=='__main__':
    for p,m,seed,final in CASES:
        z=run(p,m,seed);print('A10_REPLAY',z,flush=True)
        assert z[-1]==final
    print('ALL_A10_PRIOR_ANCHORS_REPLAYED',len(CASES),flush=True)
