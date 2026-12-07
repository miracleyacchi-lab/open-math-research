#!/usr/bin/env python3
"""Exact finite-field certificates; each vector encoded by disjoint bit masks for 1,2."""
import random,json,hashlib,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def rank3(cols):
    piv={}
    for a,b in cols:
        while a|b:
            i=(a|b).bit_length()-1
            if i not in piv:
                if (b>>i)&1:a,b=b,a
                piv[i]=a,b;break
            c,d=piv[i]
            if (a>>i)&1:c,d=d,c
            x=(a&~(c|d))|(c&~(a|b))|(b&d)
            y=(b&~(c|d))|(d&~(a|b))|(a&c)
            a,b=x,y
    return len(piv)

def vec(rng,n):
    v=[rng.randrange(3) for i in range(n)]
    while not any(v):v=[rng.randrange(3) for i in range(n)]
    return v

def factors(rng,a,b,c,r):return [[vec(rng,a),vec(rng,b),vec(rng,c)] for _ in range(r)]

def pack(entries):
    a=b=0
    for n,v in entries:
        if v==1:a|=1<<n
        elif v==2:b|=1<<n
    return a,b

def pairs(v,w):
    return [(i,j,(x*y)%3) for i,x in enumerate(v) if x for j,y in enumerate(w) if y]

def tangent_cols(fac,a,b,c):
    for x,y,z in fac:
        A,B=pack((j*c+k,v) for j,k,v in pairs(y,z))
        for i in range(a):yield A<<(i*b*c),B<<(i*b*c)
        A,B=pack((i*b*c+k,v) for i,k,v in pairs(x,z))
        for j in range(b):yield A<<(j*c),B<<(j*c)
        A,B=pack((i*b*c+j*c,v) for i,j,v in pairs(x,y))
        for k in range(c):yield A<<k,B<<k

def border_cols(base,extra,a,m,h=2):
    b=m+h
    row={ (i,j,k):n for n,(i,j,k) in enumerate((i,j,k) for i in range(a) for j in range(b) for k in range(b) if j<h or k<h) }
    for x,y,z in extra:
        yz=pairs(y,z);xz=pairs(x,z);xy=pairs(x,y)
        for i in range(a):yield pack((row[i,j,k],v) for j,k,v in yz if j<h or k<h)
        for j in range(b):yield pack((row[i,j,k],v) for i,k,v in xz if j<h or k<h)
        for k in range(b):yield pack((row[i,j,k],v) for i,j,v in xy if j<h or k<h)
    for x,y,z in base:
        xz=pairs(x,z);xy=pairs(x,y)
        for j in range(h):yield pack((row[i,j,k+h],v) for i,k,v in xz)
        for k in range(h):yield pack((row[i,j+h,k],v) for i,j,v in xy)

def grid_cols(fac,a,d,g,s):
    # Local cell: s central points, (g-1)s left-arm-only, (g-1)s right-arm-only.
    for n,(x,y,z) in enumerate(fac):
        if n<g*s:
            A,B=pack((i*d*d+k,v) for i,k,v in pairs(x,z))
            for j in range(d):yield A<<(j*d), B<<(j*d)
        if n<s or n>=g*s:
            A,B=pack((i*d*d+j*d,v) for i,j,v in pairs(x,y))
            for k in range(d):yield A<<k,B<<k
        if n<s:
            A,B=pack((j*d+k,v) for j,k,v in pairs(y,z))
            for i in range(a):yield A<<(i*d*d),B<<(i*d*d)

def cross_cols(fac,a,h):
    for x1,x2,y,z in fac:
        A,B=pack((i*h*h+k,v) for i,k,v in pairs(x2,z))
        for j in range(h):yield A<<(j*h),B<<(j*h)
        A,B=pack((i*h*h+j*h,v) for i,j,v in pairs(x1,y))
        for k in range(h):yield A<<k,B<<k

def trial(kind,args,seed):
    rng=random.Random(seed)
    if kind=='spans':
        a,m,r=args;fac=factors(rng,a,m,m,r);target=a*m*m;cols=tangent_cols(fac,a,m,m);witness=fac
    elif kind=='border':
        a,m,r=args;base=factors(rng,a,m,m,r);extra=factors(rng,a,m+2,m+2,a);target=a*(4*m+4);cols=border_cols(base,extra,a,m);witness={'base':base,'extra':extra}
    elif kind=='grid':
        a,d,g,s=args;fac=factors(rng,a,d,d,(2*g-1)*s);target=a*d*d;cols=grid_cols(fac,a,d,g,s);witness=fac
    elif kind=='cross':
        a,h=args;fac=[[vec(rng,a),vec(rng,a),vec(rng,h),vec(rng,h)] for _ in range(a)];target=a*h*h;cols=cross_cols(fac,a,h);witness=fac
    else:raise ValueError(kind)
    return rank3(cols),target,witness

def check(kind,args,start=100,tries=20):
    for j in range(tries):
        seed=start+j;rr,tt,wit=trial(kind,args,seed)
        print(kind,args,'seed',seed,'rank',rr,'/',tt,flush=True)
        if rr==tt:return {'kind':kind,'args':args,'seed':seed,'rank':rr,'target':tt,'witness':wit,'p':3}
    raise RuntimeError((kind,args,rr,tt))

def main():
    path=ROOT/'witnesses.json';out=json.loads(path.read_text()) if path.exists() else []
    cases=[('spans',(7,m,(7*m*m+2*m+4)//(2*m+5))) for m in (7,8,9,10,15,28)]+[('grid',(7,5,17,1))]+[('border',(7,m,(7*m*m+2*m+4)//(2*m+5))) for m in (9,10,15,28,85)]+[('cross',(7,2))]
    for kind,args in cases:
        if any(x['kind']==kind and x['args']==list(args) for x in out):continue
        out.append(check(kind,args));path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('WITNESSES_SHA256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    print('ALL_H1_SEEDS_AND_CROSS_VERIFIED',len(out),flush=True)
if __name__=='__main__':main()
