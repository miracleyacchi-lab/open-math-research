#!/usr/bin/env python3
from itertools import permutations
from verify_F043 import cd,minrank

def plan(a,b,c,r,superabundant):
    a,b=sorted((a,b));s=a+b-2;d=a*b-r
    if r<c or d<0:return None
    opts=[]
    for n in range(2,min(a,c)+1):
        if superabundant:
            m=max(n,cd(n*d,s));ok=m<=min(a,r)
        else:
            m=min(a,r,n*d//s);ok=m>=n
        if ok:opts.append((n,m))
    # Maximum mark capacity for subabundant; minimum necessary marks otherwise.
    worst=10**18 if superabundant else -1
    v=[worst]*(c+1);v[0]=0;prev=[None]*(c+1)
    for i in range(2,c+1):
        for n,m in opts:
            if n>i:break
            if v[i-n]==worst:continue
            new=v[i-n]+m
            if (new<v[i] if superabundant else new>v[i]):v[i]=new;prev[i]=(n,m)
    if v[c]==worst or (v[c]>r if superabundant else v[c]<r):return None
    i=c;parts=[]
    while i:
        n,m=prev[i];parts.append([n,m]);i-=n
    if not superabundant:
        excess=sum(m for n,m in parts)-r
        for part in parts:
            loss=min(excess,part[1]-part[0]);part[1]-=loss;excess-=loss
        assert excess==0
    assert sum(n for n,m in parts)==c
    return parts

def screen(Amax=14,Bmax=25,Cmax=70):
    checked=bridge=extra=0;examples=[]
    for a in range(5,Amax+1):
        for b in range(a,Bmax+1):
            for c in range(b,min(Cmax,(a-1)*(b-1))+1):
                abc=(a,b,c);N=a*b*c;D=a+b+c-2;r=cd(N,D);checked+=1
                rho=[minrank(u-1,v-1,r-1) for u,v,w in [(a,b,c),(a,c,b),(b,c,a)]]
                if None in rho:continue
                if N-(r-1)*D>1+max(rho)*2:continue
                orients=[(a,b,c),(a,c,b),(b,c,a)]
                sub=None
                for u,v,w in orients:
                    x=plan(u,v,w,r-1,False)
                    if x:sub=((u,v,w),x);break
                if sub is None:continue
                bridge+=1
                if any(plan(*o,r,True) for o in orients):continue
                extra+=1
                if len(examples)<25:examples.append((abc,r,N-(r-1)*D,tuple(rho),sub))
    print('DIFFERENTIAL_BRIDGE_SCREEN',checked,'bridge',bridge,'not_covered_by_F034_disjoint_super',extra)
    for e in examples:print('BRIDGE_EXAMPLE',e)
if __name__=='__main__':screen()
