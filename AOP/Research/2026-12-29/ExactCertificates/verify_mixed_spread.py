#!/usr/bin/env python3
"""Actual Fourier certificate for nonuniform alphabet sizes 4 and 2."""
import json
from math import prod

def req(b,msg):
    if not b:raise ValueError(msg)

def xor(s):
    r=0
    for a in s:r^=a
    return r

def syn(x,H):
    return xor(v for i,v in enumerate(H) if x>>i&1)

def instantiate(config):
    H,L,h,dims=config["H"],config["L"],config["h"],config["dims"]
    widths=[d.bit_length()-1 for d in dims]
    offset=[sum(widths[:i]) for i in range(len(dims))]
    req(all(d in (2,4) for d in dims) and sum(widths)==len(H)==len(L),"bad dimensions")
    N=prod(dims);D=1+sum(d-1 for d in dims)
    group=range(N)
    row_H=[sum(((v>>j)&1)<<i for i,v in enumerate(H)) for j in range(4)]
    W={syn(v,row_H) for v in range(16)}
    req(len(W)==16 and all(syn(v,L)==0 for v in W),"L not descended")
    F=[0]+[a<<b for b,d in zip(offset,dims) for a in range(1,d)]
    req(len(F)==D==15 and {syn(v,H)for v in F}==set(range(16))-{h} and
        {syn(v,L)for v in F}==set(range(16))-{h},"invalid feature image")
    K=[v for v in group if syn(v,H)==0]
    missing=[v for v in group if syn(v,H)==h]
    seen=set()
    for a in K:
        ball={a^v for v in F}
        req(not seen&ball,"overlapping coordinate balls")
        seen|=ball
    req(set(group)-set(missing)==seen,"wrong parent coordinate cover")
    canon=lambda v:min(v^w for w in W)
    Q={canon(v) for v in group}
    B=[v for v in Q if syn(v,L)==0]
    E=sorted(v for v in Q if syn(v,L)==h)
    seen=set()
    for a in B:
        ball={canon(a^v) for v in F}
        req(not seen&ball,"overlapping Fourier translate")
        seen|=ball
    req(Q-set(E)==seen and len(K)==len(Q)==len(missing) and len(B)==len(E),"wrong Fourier cover")
    s0=len(K)+len(B)
    req(s0*D+len(E)==N,"wrong parent rank identity")
    return missing,E,dims,offset,D,N,s0

def project(pointlist,missing,E,dims,offset,p=101):
    Q=[]
    D=1+sum(d-1 for d in dims)
    for point in pointlist:
        req(len(point)==len(dims) and all(len(v)==d and v[0]==1 and all(type(a)is int and 0<a<p for a in v)
                                      for d,v in zip(dims,point)),"bad physical point")
        V=[]
        for x in missing:
            idx=[(x>>b)&(d-1) for b,d in zip(offset,dims)]
            r=[prod(point[i][q] for i,q in enumerate(idx))%p]
            for i,d in enumerate(dims):
                for a in range(1,d):
                    r.append((prod(point[j][q] for j,q in enumerate(idx) if j!=i) if idx[i]==a else 0)%p)
            req(len(r)==D,"bad tangent chart")
            V.append(r)
        Q.append([[sum((-1 if (v&x).bit_count()%2 else 1)*r[j] for x,r in zip(missing,V))%p
                   for j in range(D)] for v in E])
    return [sum((a[t]for a in Q),[]) for t in range(len(E))]


from verify_certificates import bareiss
def verify(config):
    A,E,d,o,D,N,s0=instantiate(config)
    sf,sc=N//D,(N+D-1)//D
    rfloor,rceil=sf-s0,sc-s0
    P=config["points"];req(len(P)==rceil,"wrong number of fixed points")
    Q=project(P,A,E,d,o)
    expected=[("floor",rfloor*D,rfloor*D),("ceiling",len(E),rceil*D)]
    for key,t,maxc in expected:
        x=config[key];i,j=x["rows"],x["columns"]
        req(len(i)==len(j)==len(set(i))==len(set(j))==t and all(type(a)is int and 0<=a<len(E) for a in i)
            and all(type(a)is int and 0<=a<maxc for a in j),"bad fixed rows or columns")
        det=bareiss([[Q[r][a]for a in j]for r in i])%101
        req(det==x["det"] and det!=0,"wrong residue")
        print(f"c={config['c']} mixed dims={d}; {key}: quotient rank {t}, det mod101={det}; parent affine rank {s0*D+t}")

if __name__=="__main__":
    import sys
    with open(sys.argv[1],encoding="utf-8") as f:
        for c in json.load(f):verify(c)
    print("PASS four mixed formats, fixed physical points and exact integer Bareiss quotient checks.")
