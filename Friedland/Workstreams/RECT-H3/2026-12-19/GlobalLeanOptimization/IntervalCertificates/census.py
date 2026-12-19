"""Compare the pinned original and interval-generated masks, counting disjoint
routes. Integer census only; no external arithmetic is a Lean axiom."""
import argparse, collections, functools, hashlib, math, pathlib, runpy, time
p=argparse.ArgumentParser()
p.add_argument('original')
p.add_argument('generator')
p.add_argument('canon45')
p.add_argument('--no-original', action='store_true')
a=p.parse_args()
def read(path): return pathlib.Path(path).read_bytes()
raw=read(a.original)
assert hashlib.sha256(raw).hexdigest()=='854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5'
G=runpy.run_path(a.original)
code=read(a.generator).decode()
assert hashlib.sha256(code.encode()).hexdigest()=='5404efef1a02ceba185d01b6bdebe7b6158a126d6186c540a7547be7fd2d09b0'
from functools import lru_cache
exec('def interval'+code.split('def interval',1)[1].split('cnt=Counter()',1)[0])
primary={tuple(map(int,x.split()[:3])) for x in read(a.canon45).decode().splitlines()[1:]}
assert len(primary)==45
def hist(M,d,q,mask,side):
    """Unsorted histogram via constant bit runs, never scans a slot."""
    out=collections.Counter()
    for lo,hi in ((0,M-q),(M-q,M)):
        rem=(mask>>lo)&((1<<(hi-lo))-1)
        pre=j=0
        while j<hi-lo:
            bit=rem&1
            change=rem if not bit else ~rem
            if change==0: k=hi-lo-j
            else: k=min(hi-lo-j,(change&-change).bit_length()-1)
            assert k>0
            if bit: assert j+k<=d
            s=pre+(d-j if bit else 0)
            out[d+1-s if side==0 else 1+s]+=k
            if bit:pre+=k
            j+=k;rem>>=k
    return tuple(sorted(out.items()))
hist=functools.lru_cache(40000)(hist)
def mcount(m,d,T,t):
    if t==0:raise ValueError("supply e for zero")
    if t==1:return m
    if t>d+1:return 0
    return min(m,T//(t-1))
def cuts(A,B,e,K,ell,d1,d2):
    if ell<=0 or A[-1]+B[-1]<=K:
        return 'max',[(0,K),(1,K)]
    if A[ell-1]+B[ell-1]<=K:
        return 'one',[(0,K),(1,K),(0,A[ell-1]),(1,B[ell-1])]
    r=1
    while r<ell and A[r]+B[ell-1]<=K:r+=1
    if r==ell or A[ell-1]+B[ell-r-1]>K:
        return 'general',[]
    return 'two',[(0,K),(1,K),(0,A[r-1]),(0,A[ell-1]),(1,B[ell-r-1]),(1,B[ell-1])]
receiver=collections.Counter(); forms=collections.Counter(); rxcut=collections.defaultdict(collections.Counter)
possible=set(); countkeys=collections.defaultdict(set); runkeys=set(); hsh=hashlib.sha256()
started=time.monotonic()
for aa in range(25,48):
 packet.cache_clear();G['packet'].cache_clear()
 for b in range(aa,4*aa):
    L=aa+b-2; u=(math.isqrt((aa+3)**2+8*(aa-7)*L)-aa-3)//2
    for t in range(u+1,L-5):
       E=aa*b*L//(2*L+t); j=1
       while j+1<aa and (j+1)*(L-j)<=E:j+=1
       if E<=j*L:continue
       c=L+t;R=aa*b-E
       overlap='divisible' if R%aa==0 or R%b==0 else 'primary45' if (aa,b,c) in primary else 'pilot' if (aa,b,c)==(25,77,159) else 'residual'
       forms[overlap]+=1;receiver[overlap]+=aa
       if overlap!='residual':continue
       M,K,d,e,X=G['graph'](aa,b,t)
       S=[m*dd for m,dd in zip(M,d)]; sigma=sum(S)-sum(X);v=0;U=[]
       for i in range(aa):
          r=(i+2)%aa
          v+=S[i]-X[r]-(r+1)*sigma//aa+r*sigma//aa;U.append(v)
       lam=(min(s-x for s,x in zip(S,U))-min(U))//2
       Y=[u+lam for u in U];assert v==0 and sigma>=0 and all(0<=y<=s for y,s in zip(Y,S))
       args=[(M[i],d[i],K[(i+2)%aa],K[(i+3)%aa],Y[i]) for i in range(aa)]
       possible.update(args)
       masks=[packet(*x) for x in args]
       assert None not in masks
       old=None if a.no_original else [G['packet'](*x) for x in args]
       hsh.update((f'{aa},{b},{c}\n').encode())
       allindep=True
       for g in range(aa):
          i,j=(g-2)%aa,(g-3)%aa; ell=M[i]+M[j]-e[g]
          assert max(M[i],M[j])<=e[g] and S[i]-Y[i]+Y[j]>=X[g]
          T1,T2=S[i]-Y[i],Y[j]
          deg=max(d[i],d[j])+1<=K[g] and (ell<=0 or d[i]+d[j]+2<=K[g])
          indep=deg or (mcount(M[i],d[i],T1,K[g]+1)==0 and mcount(M[j],d[j],T2,K[g]+1)==0 and all(mcount(M[i],d[i],T1,x)+mcount(M[j],d[j],T2,K[g]+1-x)<=e[g] for x in range(1,K[g]+1)))
          if indep:
             receiver['degree' if deg else 'moment']+=1;continue
          allindep=False
          for mode,data in (('new',masks),('old',old)):
             if data is None:continue
             A,B=data[i][0],data[j][1]
             assert A[-1]<=K[g] and B[-1]<=K[g]
             tag,qs=cuts(A,B,e[g],K[g],ell,d[i],d[j])
             rxcut[mode][tag]+=1
             qs={(side,v) for side,v in qs if v<d[(i,j)[side]]+1}
             rxcut[mode]['queries']+=len(qs)
             for side,v in qs:
                own=(i,j)[side];q,mask=data[own][2:4]
                countkeys[mode].add((M[own],d[own],q,mask,side,v+1))
             if mode=='new':
                h1=hist(M[i],d[i],*data[i][2:4],0);h2=hist(M[j],d[j],*data[j][2:4],1)
                assert {x:n for x,n in h1}==collections.Counter(A) and {x:n for x,n in h2}==collections.Counter(B)
                ts={K[g]+1} | {x for x,_ in h1} # right endpoints before a drop in count A
                assert all(sum(n for x,n in h1 if x>=v) + (e[g] if K[g]+1-v==0 else sum(n for x,n in h2 if x>=K[g]+1-v))<=e[g] for v in ts)
                rxcut['new']['breakpoints']+=len(ts)
                runkeys.add((e[g],K[g],h1,h2))
       forms['all_capacity_mask_independent' if allindep else 'still_mask_dependent']+=1
print('forms',dict(forms));print('receivers',dict(receiver));print('groups',dict(rxcut))
print('distinct residual donor signatures',len(possible))
print('unique threshold queries',{x:len(y) for x,y in countkeys.items()},'unique compressed paired histograms',len(runkeys))
print('residual triple SHA256',hsh.hexdigest(),'seconds',time.monotonic()-started)
