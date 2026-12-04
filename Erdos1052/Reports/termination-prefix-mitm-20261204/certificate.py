"""All-size 1951-branch prefix certificate. No assumed prime-size/depth/count cap.
Usage: python certificate.py [--reverse] [--prior PATH_TO_PRIOR_AUDIT]
The prior audit is Reports/source-free-prefix-20261204/audit.py, pinned Git blob.
"""
import sys,json,hashlib,importlib.util
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
from math import prod
from bisect import bisect_left
REV='--reverse' in sys.argv
prior=Path(sys.argv[sys.argv.index('--prior')+1]) if '--prior' in sys.argv else Path(__file__).resolve().parent.parent/'source-free-prefix-20261204'/'audit.py'
b=prior.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='3b1461d617ad914895bbd5a0c19303a258801ece'
spec=importlib.util.spec_from_file_location('prior_audit',prior);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
B,C,SCALE=1_000_000,2_000_000,10**30
@lru_cache(None)
def logint(x):
    assert 1<=x<=2
    t=(x-1)/(x+1);z=F(0);v=t;k=0
    while True:
        z+=2*v/(2*k+1);v*=t*t;k+=1
        rem=2*v/((2*k+1)*(1-t*t))
        if rem*SCALE<1:break
    a=z*SCALE;b=(z+rem)*SCALE
    return a.numerator//a.denominator,-(-b.numerator//b.denominator)
def logprod(xs):
    l=h=0
    for x in xs:
        a,b=logint(x);l+=a;h+=b
    return l,h

def main():
    G,ch,fp,mask,leaves,req=A.build('1951',C)
    req.update([2557,5077,5113]);amin=2+sum(A.v2(p+1) for p in req);assert amin==98
    need=[(mask[p],p) for p in req];mand=0
    for m,p in need:mand|=m
    labels=[p for p in G if p<=B];lb={p:1<<i for i,p in enumerate(labels)}
    oldlabels=[p for p in labels if p<=100_000];oldmask=(1<<len(oldlabels))-1
    rows=[p for p in labels if not any(mask[p]&m and r not in G[p] for m,r in need)]
    comps=[]
    for p in rows:
        m=mask[p];same=[i for i,c in enumerate(comps) if c&m]
        for i in reversed(same):m|=comps.pop(i)
        comps.append(m)
    assert all(not a&b for i,a in enumerate(comps) for b in comps[i+1:]) and not mand&~sum(comps)
    by=defaultdict(list)
    for p in rows:
        m=mask[p]
        while m:k=m&-m;by[k].append(p);m^=k
    mp={}
    for p in G:
        if p>B:
            for q in ch[p]:
                if q<=B:mp.setdefault(q,p)
    cost=lambda p:F(mp.get(p,C+1)+1,mp.get(p,C+1)-1)
    # Row: lower/upper log F, lower/upper log weighted U, root count, label bitmask.
    logs={}
    for p in rows:
        l,h=logprod(F(q+1,q) for q in G[p]);v,w=logint(cost(p))
        logs[p]=(l,h,l+v,h+w,1,sum(lb[q] for q in G[p]))
    ls,eta=A.high_leaves(B,32,18);high_count=len(ls);tlo,thi=logprod([F(p+1,p-1) for p in ls]+[1/(1-eta)])
    t0,t1=logint(F(3,2));a0,a1=logint(1+F(1,2**amin));e0,e1=logint(1+F(1,5**41))
    Llo,Lhi=t0-a1-e1,t1-a0-e0
    zero=(0,0,0,0,0,0)
    def add(a,b):
        assert not a[5]&b[5]
        return tuple(a[i]+b[i] for i in range(5))+(a[5]|b[5],)
    def component(rem):
        if not rem:yield zero;return
        k=1<<(rem.bit_length()-1) if REV else rem&-rem
        if not k&mand:yield from component(rem^k)
        for p in by[k]:
            m=mask[p]
            if m&rem==m:
                for r in component(rem^m):yield add(logs[p],r)
    groups=[list(component(m)) for m in comps];counts=sorted(map(len,groups));assert all(counts)
    halves=[[],[]];sizes=[1,1]
    for g in sorted(groups,key=len,reverse=True):
        i=0 if sizes[0]<=sizes[1] else 1
        halves[i].append(g);sizes[i]*=len(g)
    if REV:halves.reverse();sizes.reverse()
    def gen(gs,i=0,r=zero):
        if i==len(gs):yield r;return
        for x in gs[i]:yield from gen(gs,i+1,add(r,x))
    L,R=[list(gen(h)) for h in halves];assert [len(L),len(R)]==sizes
    print('half counts',sizes,'packings',prod(sizes),file=sys.stderr,flush=True)
    # Outer interval tests: l sum < upper log target, u sum >= lower log required - upper log tail.
    # Inner tests reverse all interval directions. Equality of counts proves exact classifications.
    def sweep(L,R,inner=False,reverse=False):
        fi,ui=(1,2) if inner else (0,3)
        fcap=t0 if inner else t1;umin=Lhi-tlo if inner else Llo-thi
        # Convert suffix U query to prefix -U, then exchange the two sweep dimensions.
        if reverse:
            xidx,yidx=fi,ui;sgnx,sgny=1,-1
            xbound=lambda r:fcap-r[fi];ybound=lambda r:r[ui]-umin
            strictx=True;stricty=False
        else:
            xidx,yidx=ui,fi;sgnx,sgny=-1,1
            xbound=lambda r:r[ui]-umin;ybound=lambda r:fcap-r[fi]
            strictx=False;stricty=True
        from bisect import bisect_right
        R=sorted(R,key=lambda r:sgny*r[yidx]);keys=[sgny*r[yidx] for r in R];n=len(R)
        order=sorted(range(n),key=lambda i:sgnx*R[i][xidx]);L=sorted(L,key=xbound)
        bit=[0]*(n+1);bf=[-1]*(n+1);br=[-1]*(n+1)
        def insert(j):
            i=j+1
            while i<=n:
                bit[i]+=1
                if bf[i]<0 or R[j][1]>R[bf[i]][1]:bf[i]=j
                if br[i]<0 or R[j][4]>R[br[i]][4]:br[i]=j
                i+=i&-i
        def query(i):
            cnt=0;j=-1;k=-1
            while i:
                cnt+=bit[i]
                if bf[i]>=0 and (j<0 or R[bf[i]][1]>R[j][1]):j=bf[i]
                if br[i]>=0 and (k<0 or R[br[i]][4]>R[k][4]):k=br[i]
                i-=i&-i
            return cnt,j,k
        at=0;surv=0;best=-1;rootmax=0;wit=0;common=None
        for r in L:
            a=xbound(r)
            while at<n:
                v=sgnx*R[order[at]][xidx]
                if v>a or strictx and v==a:break
                insert(order[at]);at+=1
            j=(bisect_left if stricty else bisect_right)(keys,ybound(r));cnt,k,z=query(j);surv+=cnt
            if cnt:
                if r[1]+R[k][1]>best:best=r[1]+R[k][1];wit=r[5]|R[k][5]
                rootmax=max(rootmax,r[4]+R[z][4]);common=r[5] if common is None else common&r[5]
        return surv,best,rootmax,wit,common
    c,b,r,w,cl=sweep(L,R,reverse=REV)
    c2,b2,r2,w2,cr=sweep(R,L,reverse=not REV)
    assert (c,b,r)==(c2,b2,r2) and 0<c and b<Llo
    inner=sweep(L,R,inner=True,reverse=not REV)[0];assert inner==c
    print('outer and inner',c,'root cap',r,'gap',Llo-b,file=sys.stderr,flush=True)
    common=cl|cr
    # Group by exact low-label projection and remove dominated rows.
    def pareto(rows):
        g=defaultdict(list)
        for a,b,c,d,r,m in rows:g[m&oldmask].append((a,d))
        out={}
        for m,ls in g.items():
            ls.sort(key=lambda r:(r[0],-r[1]));best=-1;v=[]
            for l,u in ls:
                if u>best:v.append((l,u));best=u
            out[m]=v
        return out
    DL,DR=pareto(L),pareto(R);del L,R
    sig=[]
    for m,ls in DL.items():
        for n,rs in DR.items():
            assert not m&n
            j=len(rs)-1
            for l,u in ls:
                while j>=0 and l+rs[j][0]>=t1:j-=1
                if j<0:break
                if u+rs[j][1]>=Llo-thi:sig.append(m|n);break
    assert len(sig)==len(set(sig));sig.sort();assert sig
    # Every surviving projection also passes the earlier exact 100000 filter.
    oldmp={}
    for p in G:
        if 100_000<p<=1_000_000:
            for q in ch[p]:
                if q<=100_000:oldmp.setdefault(q,p)
    os,oe=A.high_leaves(100_000,24,12);oldtail=prod(F(q+1,q-1) for q in os)/(1-oe)
    target=F(3,2)/(1+F(1,2**amin))/(1+F(1,5**41))
    oldmax=F(0);oldR=0
    for m in sig:
        S={p for p in oldlabels if m&lb[p]};assert req<=S
        children=[q for p in S for q in ch[p]];assert set(children)<=S and len(children)==len(set(children))
        roots=S-set(children);f=prod(F(p+1,p) for p in S)
        assert f<F(3,2) and f*prod(F(oldmp.get(q,1_000_001)+1,oldmp.get(q,1_000_001)-1) for q in roots)*oldtail>=target
        oldmax=max(oldmax,f);oldR=max(oldR,len(roots))
    gap=F(Llo-b,SCALE);ls2,eta2=A.high_leaves(B,60,40)
    def tail(t):return F(2*r,t-1)+sum((F(2,p-1) for p in ls2 if p>=t),eta2)
    lo=B;hi=2*B
    while tail(hi)>=gap:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if tail(m)<gap:hi=m
        else:lo=m
    assert tail(hi)<gap<=tail(hi-1)
    sigblob='\n'.join(map(str,sig))+'\n'
    if '--masks' in sys.argv:Path(sys.argv[sys.argv.index('--masks')+1]).write_text(sigblob)
    out={'B':B,'C':C,'a_min':amin,'eligible':len(G),'low':len(labels),'filtered':len(rows),'leaf_components':len(groups),'component_counts':counts,'half_counts':sorted(sizes),'total_packings':prod(sizes),'scale':SCALE,'exact_relaxed_survivors':c,'inner_count':inner,'log_target_lower':Llo,'log_prefix_upper':b,'log_gap_lower':Llo-b,'max_prefix_roots':r,'next_prime_upper':hi-1,'high_leaf_count':high_count,'refined_high_leaf_count':len(ls2),'mandatory_through_B':[p for p in labels if common&lb[p]],'projected_prefix_count':len(sig),'projection_sha256':hashlib.sha256(sigblob.encode()).hexdigest(),'old_prefix_max':str(oldmax),'old_root_cap':oldR,'projection_labels':oldlabels}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
