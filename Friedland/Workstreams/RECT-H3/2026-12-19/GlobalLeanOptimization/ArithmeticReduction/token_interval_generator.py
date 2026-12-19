#!/usr/bin/env python3
"""Test a short constructive subset rule for the two stride-2 token blocks.
This integer replay does not itself prove Lean acceptance of a packet or format.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import isqrt
import resource,runpy,sys,time
h=sha256(open(sys.argv[1],"rb").read()).hexdigest()
assert h=="854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5"
g=runpy.run_path(sys.argv[1])
def interval(base,n,k):
    hi=k*base-k*(k-1)
    return hi-2*k*(n-k),hi
def positions(n,k,t):
    assert 0<=k<=n and 0<=t<=k*(n-k)
    if k==0:return ()
    q,r=divmod(t,k)
    inds=tuple(i+q+(i>=k-r) for i in range(k))
    assert len(set(inds))==k and max(inds)<n and sum(inds)==k*(k-1)//2+t
    return inds
@lru_cache(16000)
def packet(M,d,A,B,y):
    q=min(d,M-d-1)
    if q==d-1 and y%2:q-=1
    k=M-q
    assert 0<=q<=d and k>=d+1
    forced=int(min(A,B)<=d)
    fC=min(forced,d)
    fT=min(forced,q)
    C=(k+d-1-2*fC,d-fC,fC,0)
    T=(d+q-1-2*fT,q-fT,fT,k)
    need=y
    bits=0
    if forced and A<=d:
        if fC: bits|=1;need-=k+d-1
        if fT: bits|=1<<k;need-=d+q-1
    tests=0
    for cc in range(C[1]+1):
        cl,ch=interval(C[0],C[1],cc)
        found=False
        if cl>need:continue
        for tc in range(T[1]+1):
            tests+=1
            tl,th=interval(T[0],T[1],tc)
            if not cl+tl<=need<=ch+th or (ch+th-need)%2:continue
            x=max(cl,need-th)
            x+=(ch-x)%2
            if x>min(ch,need-tl):continue
            for data,amount,nn,hi in ((C,x,cc,ch),(T,need-x,tc,th)):
                for i in positions(data[1],nn,(hi-amount)//2):bits|=1<<(data[2]+data[3]+i)
            found=True
            break
        if found:break
    else:return None
    sec=[]
    for lo,hi in [(0,k),(k,M)]:
        pre=0
        for j in range(lo,hi):
            v=(bits>>j)&1
            sec.append(pre+max(d-j+lo,0)*v)
            pre+=v
    assert len(sec)==M and sum(sec)==y and all(0<=s<=d for s in sec)
    return sorted(d+1-x for x in sec),sorted(1+x for x in sec),q,bits,tests

cnt=Counter()
alt_hash=sha256()
started=time.perf_counter()
for a in range(25,48):
 packet.cache_clear()
 for b in range(a,4*a):
    L=a+b-2
    u=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
    for t in range(u+1,L-5):
        E=a*b*L//(2*L+t)
        j=1
        while j+1<a and (j+1)*(L-j)<=E:j+=1
        if E<=j*L:continue
        cnt["paired"]+=1
        M,K,d,e,X=g["graph"](a,b,t)
        S=[m*dd for m,dd in zip(M,d)]
        sig=sum(S)-sum(X);assert sig>=0
        U=[]; z=0
        for i in range(a):
            r=(i+2)%a
            z+=S[i]-X[r]-(r+1)*sig//a+r*sig//a
            U.append(z)
        assert z==0
        lam=(min(S[i]-U[i] for i in range(a))-min(U))//2
        Y=[v+lam for v in U]
        p=[packet(M[i],d[i],K[(i+2)%a],K[(i+3)%a],Y[i]) for i in range(a)]
        cnt["donors"]+=a
        if None in p:
            cnt["no_target_mass_format"]+=1;cnt["no_target_mass_donor"]+=p.count(None)
            continue
        ok_all=True
        for r in range(a):
            i,j=(r-2)%a,(r-3)%a
            A,B=p[i][0],p[j][1]
            assert sum(A)+sum(B)-len(A)-len(B)==S[i]-Y[i]+Y[j]>=X[r]
            A=[0]*(e[r]-len(A))+A
            B=[0]*(e[r]-len(B))+B
            assert len(A)==len(B)==e[r]
            ok=all(x+y<=K[r] for x,y in zip(A,reversed(B)))
            cnt["capacity_pass_receivers"]+=int(ok)
            ok_all &= ok
        if ok_all:
            cnt["capacity_pass_formats"]+=1
            alt_hash.update((f"{a},{b},{t},"+','.join(f"{v[2]}:{v[3]}" for v in p)+"\n").encode('ascii'))
assert cnt['paired']==28335 and cnt['donors']==983129
print(dict(cnt))
print("SHA256(pass formats alternate masks)",alt_hash.hexdigest())
print("wall_s",round(time.perf_counter()-started,3),"maxRSS_KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
