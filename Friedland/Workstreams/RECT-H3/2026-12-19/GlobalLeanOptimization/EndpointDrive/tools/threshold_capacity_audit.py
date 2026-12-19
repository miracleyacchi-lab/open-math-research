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
# Every descriptor is length, proven lower bound, proven upper bound,
# exact sum of (literal) positive physical weights, not a surrogate.
def norm(N,l,u,S):
    assert 0<N and N*l<=S<=N*u
    return N,max(l,S-(N-1)*u),min(u,S-(N-1)*l),S

def count(F,t):
    N,l,u,S=F
    if t<=l:return N
    if t>u:return 0
    return min(N,(S-N*l)//(t-l))

def pointwise(A,B,e,D):
    if count(A,D) or count(B,D):return False
    return all(count(A,D-s)+count(B,s)<=e for s in range(1,D))

def endpoint(A,B,e,D):
    # Reclassify threshold 0 as padding, not a genuine positive weight count.
    if count(A,D) or count(B,D):return False
    n,a,x,SA=A
    m,b,y,SB=B
    al,be=SA-n*a,SB-m*b
    grid=sorted({max(1,min(D,s)) for s in (1,D,D-x,D-SA//n,SB//m+1,y+1)})
    for l,h0 in zip(grid,grid[1:]):
        h=h0-1
        rA=SA//n<D-l<=x
        rB=SB//m<l<=y
        if rA and rB:
            def q(s):
                v,w=D-s-a,s-b
                assert min(v,w)>0
                return (e+1)*v*w-al*w-be*v
            if q(l)<=0 or q(h)<=0:return False
        else:
            if count(A,D-h)+count(B,h)>e and rA:return False
            if count(A,D-l)+count(B,l)>e and not rA:return False
    return True

receiver=collections.Counter()
forms=collections.Counter()
examples={}
started=time.monotonic()
for aa in range(25,48):
    packet.cache_clear();G['packet'].cache_clear()
    for b in range(aa,4*aa):
        L=aa+b-2; u=(math.isqrt((aa+3)**2+8*(aa-7)*L)-aa-3)//2
        for t in range(u+1,L-5):
            E=aa*b*L//(2*L+t); j=1
            while j+1<aa and (j+1)*(L-j)<=E:j+=1
            if E<=j*L:continue
            c=L+t; R=aa*b-E
            overlap='divisible' if R%aa==0 or R%b==0 else 'primary45' if (aa,b,c) in primary else 'pilot' if (aa,b,c)==(25,77,159) else 'residual'
            forms[overlap]+=1
            if overlap!='residual':continue
            M,K,d,e,X=G['graph'](aa,b,t)
            S=[m*dd for m,dd in zip(M,d)]; sigma=sum(S)-sum(X);v=0;U=[]
            for i in range(aa):
                r=(i+2)%aa
                v+=S[i]-X[r]-(r+1)*sigma//aa+r*sigma//aa;U.append(v)
            lam=(min(s-x for s,x in zip(S,U))-min(U))//2
            Y=[u+lam for u in U];assert v==0 and sigma>=0 and all(0<=y<=s for y,s in zip(Y,S))
            masks=[packet(M[i],d[i],K[(i+2)%aa],K[(i+3)%aa],Y[i]) for i in range(aa)]
            assert None not in masks
            remain=0
            for g in range(aa):
                i,j=(g-2)%aa,(g-3)%aa; ell=M[i]+M[j]-e[g]; E0=e[g]; D=K[g]+1
                assert max(M[i],M[j])<=E0 and S[i]-Y[i]+Y[j]>=X[g]
                T1,T2=S[i]-Y[i],Y[j]
                deg=max(d[i],d[j])+1<=K[g] and (ell<=0 or d[i]+d[j]+2<=K[g])
                A0=(M[i],1,d[i]+1,M[i]+T1);B0=(M[j],1,d[j]+1,M[j]+T2)
                if deg or pointwise(A0,B0,E0,D):
                    receiver['degree' if deg else 'moment']+=1
                    continue
                receiver['baseline_residual']+=1
                A,B=norm(*A0),norm(*B0)
                ma,mb=pointwise(A,B,E0,D),endpoint(A,B,E0,D)
                assert not mb or ma
                if ma:receiver['universal_pointwise']+=1
                if mb:receiver['universal_endpoint']+=1
                # The same fixed Plan paint produces donor labels. Derive
                # exact extrema and sum from its constant runs.
                h1=hist(M[i],d[i],*masks[i][2:4],0)
                h2=hist(M[j],d[j],*masks[j][2:4],1)
                assert sum(n for _,n in h1)==M[i] and sum(n for _,n in h2)==M[j]
                sum1=sum(w*n for w,n in h1);sum2=sum(w*n for w,n in h2)
                assert sum1==M[i]+T1 and sum2==M[j]+T2
                AX=norm(M[i],h1[0][0],h1[-1][0],sum1)
                BX=norm(M[j],h2[0][0],h2[-1][0],sum2)
                aa1,bb=pointwise(AX,BX,E0,D),endpoint(AX,BX,E0,D)
                assert not bb or aa1
                if aa1:receiver['paint_extrema_pointwise']+=1
                if bb:receiver['paint_extrema_endpoint']+=1
                # This is a pure increment over original independent gates.
                if bb and not mb:receiver['paint_extrema_endpoint_only']+=1
                if not bb:remain+=1
                for label,val in [('universal_endpoint',mb),('paint_extrema_endpoint',bb),('pointwise_only',aa1 and not bb)]:
                    if val and label not in examples:examples[label]=(aa,b,c,g,A,B,AX,BX,e[g],D)
            if remain:forms['still_after_paint_endpoint']+=1
print('forms',dict(forms))
print('receivers',dict(receiver))
print('examples',examples)
print('seconds',round(time.monotonic()-started,3))
assert receiver['degree']+receiver['moment']==457921 and receiver['baseline_residual']==484888
