from math import gcd,lcm
from functools import lru_cache
from itertools import product
from collections import Counter
from time import perf_counter
from scan import params,cd,cap,prefix_cap

@lru_cache(maxsize=100000)
def proj_cap(h,e,v,B,t):
    lo,hi=0,h
    while lo<hi:
        p=(lo+hi+1)//2
        if all(j*(h-p)>=v*max(0,t+B[j-1]-e) for j in range(1,p+1)):lo=p
        else:hi=p-1
    return lo

def mixed_cap(F,W,H,e,V,B,col=None,row=None,corners=None):
    dim=sum(f*h for f,h in zip(F,H));lo=max(0,dim-W*e);hi=dim
    if not W or not dim:return dim
    if col is None:col=[None]*len(F)
    if corners is None:corners=[None]*len(F)
    if row is not None:hi=min(hi,row)
    for i,(f,h) in enumerate(zip(F,H)):
        if f and col[i] is not None:
            hi=min(hi,col[i]+h)
            if corners[i] is not None:hi=min(hi,col[i]+row-corners[i])
    assert hi>=lo
    def test(x):
        if x<=max(0,dim-W*e):return True
        t=cd(W*e-dim+x,W)
        if row is not None:t=max(t,e+x-row)
        if t>e:return False
        tot=0
        for i,(f,h,v) in enumerate(zip(F,H,V)):
            if not f:continue
            pp=proj_cap(h,e,min(W,v),B[:h],t)
            if col[i] is not None and x-col[i]>pp:return False
            tot+=f*pp
        return x<=tot
    while lo<hi:
        x=(lo+hi+1)//2
        if test(x):lo=x
        else:hi=x-1
    return lo

def prefix_mixed(F,W,H,e,V,B,depth=1):
    ranges=[range(max(0,f-depth),f+1) for f in F];ws=max(0,W-depth);U={}
    for ff in product(*ranges):
      dim=sum(f*h for f,h in zip(ff,H))
      for ww in range(ws,W+1):
        row=U.get((ff,ww-1));cols=[];corners=[]
        for i,f in enumerate(ff):
            smaller=tuple(x-(j==i) for j,x in enumerate(ff))
            c=U.get((smaller,ww));cols.append(c)
            corners.append(max(0,dim-H[i]-(ww-1)*e) if row is not None and c is not None else None)
        U[ff,ww]=mixed_cap(ff,ww,H,e,V,B,cols,row,corners)
    return U[F,W]

def main(a_max=12,b_max=30,depth=1):
    cnt=Counter();examples=[];t0=perf_counter()
    for a in range(4,a_max+1):
      for b in range(a,b_max+1):
       for d in range(2,b-1):
        z=params(a,b,d)
        if z is None:continue
        S,D,r,L,e,u,qmax,B=z
        if qmax<1:continue
        lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
        for c in range(lo,hi+1):
          k=r-c;f=r-k*L
          if f<=1:continue
          gd=lcm(gcd(r,a),gcd(r,b),gcd(r,c));cnt['eligible']+=1
          opts=[(q,d-e-q*e,k-f*(q+1),(b-L-1)//L-q) for q in range(qmax+1)]
          if any(prefix_cap(f,w,h,e,V,B,3)<gd for q,h,w,V in opts):cnt['uniform_prefix_zero']+=1;continue
          # Compare every adjacent mixed allocation in the preceding method first.
          mixes=[];old=False
          for q in range(qmax):
            H=(d-e-q*e,d-e-(q+1)*e);V=((b-L-1)//L-q,(b-L-1)//L-q-1)
            for t in range(1,f):
              F=(f-t,t);W=k-f*(q+1)-t
              v=mixed_cap(F,W,H,e,V,B)
              if v<gd:old=True;break
              mixes.append((q,F,W,H,V,v))
            if old:break
          if old:cnt['old_mixed_zero']+=1;continue
          best=min([x[-1] for x in mixes],default=10**30);found=False;improved=False
          for q,F,W,H,V,U in mixes:
            U2=prefix_mixed(F,W,H,e,V,B,depth);assert U2<=U
            improved|=U2<U
            if U2<gd:
              cnt['extra_mixed_prefix']+=1;cnt['perfect']+=int(r*S==c*D)
              if len(examples)<25:examples.append((a,b,c,r,d,L,e,u,gd,q,F,W,H,V,U,U2))
              found=True;break
          cnt['improved_some_mixed']+=improved
      print('a',a,'count',dict(cnt),'seconds',round(perf_counter()-t0,2),flush=True)
    print('FINAL',dict(cnt));print('examples',examples)
if __name__=='__main__':
    import sys
    main(*map(int,sys.argv[1:]))
