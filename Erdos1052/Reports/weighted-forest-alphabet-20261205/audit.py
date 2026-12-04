"""Exact rational upper bounds and integer contraction certificates. Requires numpy/scipy."""
from fractions import Fraction as F
from math import lcm, prod
import json
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix

Q=5*7*11*13
D=10**12
DEN=10**9
STATES=[r for r in range(Q) if r%5 and all(r%p not in (0,p-1) for p in (7,11,13))]

def order(a,p):
    x=1
    for i in range(1,p):
        x=x*a%p
        if x==1:return i
    raise AssertionError

def upper(base,s):
    a,b=s.numerator,s.denominator
    lo,hi=0,DEN
    while hi-lo>1:
        m=(lo+hi)//2
        if m**b*base**a>=DEN**b:hi=m
        else:lo=m
    assert hi**b*base**a>=DEN**b and (hi-1)**b*base**a<DEN**b
    return F(hi,DEN)

def ceil(f):return -(-f.numerator//f.denominator)

def setup(s,lam):
    x=upper(2,s);y=upper(5,s)*lam
    H=lcm(2,*(order(2,p) for p in (5,7,11,13)))
    W=lcm(2,*(order(5,p) for p in (7,11,13)))
    weights={}
    for h in range(1,H+1):
        u=x**h/(1-x**H);m=pow(2,h,Q)
        if h%2:weights[m]=weights.get(m,F(0))+u
        for w in range(1,W+1):
            if (h+w)%2:
                z=m*pow(5,w,Q)%Q
                weights[z]=weights.get(z,F(0))+u*y**w/(1-y**W)
    wei={m:ceil(D*v) for m,v in sorted(weights.items())}
    # Every row sum <= total rounded multiplier weights.
    lookup={p:i for i,p in enumerate(STATES)}
    rows=[];cols=[];data=[]
    for i,p in enumerate(STATES):
        for m,v in wei.items():
            q=(m*p-1)%Q
            if q in lookup:rows.append(i);cols.append(lookup[q]);data.append(v)
    A=csr_matrix((np.array(data,dtype=np.int64),(rows,cols)),shape=(len(STATES),len(STATES)))
    return x,y,H,W,wei,A

def cert(s,lam,target):
    x,y,H,W,wei,A=setup(s,lam);rowcap=sum(wei.values());u=np.full(len(STATES),1000,dtype=np.int64)
    for it in range(1,20001):
        assert rowcap*int(u.max())+D<2**63
        v=A@u
        # Compare using Python integers; this avoids overflow in cross-products.
        if all(int(t)*target.denominator<=D*int(z)*target.numerator for t,z in zip(v,u)):
            break
        u=(v+D-1)//D+1000
    else:raise RuntimeError('contraction not established')
    vv=[int(vv) for vv in u]
    rowrat=max(F(int(t),D*int(z)) for t,z in zip(v,u))
    f=x/((1-x)*(1-y));K=F(max(vv),min(vv))/(1-target);G=1+f*K
    # Extra exponent reserve delta=target_sigma-s pays for distinct leaf pairs.
    sigma=F(61,100) if lam==1 else F(1,3)
    delta=sigma-s
    assert delta>0
    d=0
    while 2**d<4*max(f,F(1))*G:d+=1
    L0=ceil((6*F(d+1)/delta)**2)
    log2C=(d+1)*(2*L0+8)+L0.bit_length()+3
    return dict(s=str(s),lam=str(lam),sigma=str(sigma),delta=str(delta),x=str(x),y=str(y),H=H,W=W,scale=D,states=STATES,weights=wei,vector=vv,iterations=it,edges=A.nnz,contraction=str(target),actual_max_ratio=str(rowrat),min_u=min(vv),max_u=max(vv),f=str(f),K=str(K),G=str(G),d=d,L0=L0,log2C=log2C)

if __name__=='__main__':
    out=[cert(F(3,5),F(1),F(99999,100000)),cert(F(8,25),F(1,100),F(9999,10000))]
    p=Path(__file__).with_name('certificate.json');p.write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    for z in out:print({k:z[k] for k in ['s','lam','sigma','H','W','iterations','edges','contraction','actual_max_ratio','min_u','max_u','d','L0','log2C']})
