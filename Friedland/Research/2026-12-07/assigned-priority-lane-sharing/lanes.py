from math import ceil
from functools import lru_cache
from scan import parameters,previous,plan,cd,expected
from routing import route

def core_marks(h,k):
    # distinct coordinate cells, with balanced row and column degrees
    assert 0<=k<=h*h
    return [(l%h,(l%h+l//h)%h) for l in range(k)]

def core_caps(h,marks,ids):
    from collections import Counter
    ys=Counter(marks[l][0] for l in ids);zs=Counter(marks[l][1] for l in ids)
    C=D=0;M=set(marks)
    for u in range(h):
      for v in range(h):
        if (u,v) in M:continue
        q=ys[u]+zs[v]
        C+=q>=1;D+=q>=2
    return C,D

def balanced_even(t):return 2*(t//2),2*(t-t//2)

def good(A,e,c,t,C,D):
    a=max(0,A+2*e*t);u,v=balanced_even(t);r0=max(0,a-c*u);r1=max(0,a-c*v)
    return max(r0,r1)<=min(a,C) and r0+r1<=min(a,C)+D

def minslots(A,e,c,W,C,D):
    if good(A,e,c,0,C,D):return 0
    if c<=2*e:return None
    L=W//2;ans=None
    for parity in (0,1):
      lo=0;hi=(L-parity)//2
      if hi<0 or not good(A,e,c,2*hi+parity,C,D):continue
      while lo<hi:
        mid=(lo+hi)//2
        if good(A,e,c,2*mid+parity,C,D):hi=mid
        else:lo=mid+1
      t=2*lo+parity
      ans=t if ans is None else min(ans,t)
    return ans

def single(d,m,*,h_extra=0):
    s,r,h0,k0,W0,e0=parameters(d,m);h=h0+h_extra;k=k0+s*h_extra;W=m-h;e=d-h
    if not(1<=h<=d and 1<=k<=h*h and W>=2):return None
    A=h*h-k-e*W
    if A<=0:return (h,k,W,e,A,0,0,[])
    c=min(d,2*(e+1));slots=(W-(3 if W%2 else 0))//2
    # each mark is a lane, unused lanes allowed; one core owner per nonempty lane
    T0=minslots(A,e,c,W,0,0)
    if T0 is None or T0<=0:return None
    marks=core_marks(h,k)
    # exact row/col counts for balanced marks, no O(h^2) scan
    ys=[0]*h;zs=[0]*h
    for i,j in marks:ys[i]+=1;zs[j]+=1
    sizes=[];cache={}
    for i,j in marks:
      C=2*h-ys[i]-zs[j]
      if C not in cache:cache[C]=minslots(A,e,c,W,C,0)
      T1=cache[C]
      if T1 is None or T1>slots:sizes.append(0)
      else:sizes.append(1+(slots-T1)//T0)
    if sum(sizes)<s:return None
    return (h,k,W,e,A,T0,slots,sizes)

if __name__=='__main__':
  counts=dict(total=0,old=0,new=0,union=0,extra=0,extra_k_gt_h=0)
  examples=[];linear=[]
  for d in range(4,41):
    for m in range(2*d+2,previous(d)):
      old=plan(d,m) is not None or route(d,m) is not None
      z=single(d,m);new=z is not None
      counts['total']+=1;counts['old']+=old;counts['new']+=new;counts['union']+=old or new;counts['extra']+=new and not old
      if new and not old:
        counts['extra_k_gt_h']+=z[1]>z[0]
        if len(examples)<25:examples.append((2*d+2,m,*z[:7]))
        if m<=4*(d+1):linear.append((m/(2*d+2),2*d+2,m,*z[:7]))
  print(counts,flush=True)
  print('examples',examples,flush=True)
  print('linear',sorted(linear)[:15],flush=True)

def single_schedule(d,m):
    z=single(d,m)
    assert z is not None
    h,k,W,e,A,T0,slots,caps=z;s=d+1;c=min(d,2*(e+1));marks=core_marks(h,k)
    active=[{} for _ in range(slots)];core=[[] for _ in range(s)];lane=[-1]*s
    pos=0
    if A>0:
      for l,cap in enumerate(caps):
        p=min(s-pos,cap)
        if p<=0:continue
        C,D=core_caps(h,marks,[l]);assert D==0
        t1=minslots(A,e,c,W,C,D);core[pos].append(l);offset=0
        for j in range(p):
          t=t1 if j==0 else T0;i=pos+j;lane[i]=l
          assert good(A,e,c,t,C if j==0 else 0,0)
          B0,B1=balanced_even(t)
          for jsc,B in enumerate((B0,B1)):
            for u in range(B//2):
              active[offset][i]=(jsc,[l]);offset+=1
          assert offset<=slots
        pos+=p
        if pos==s:break
      assert pos==s
    blocks=[(2,S) for S in active]
    rem=W-2*slots
    if rem:assert rem>=2;blocks.append((rem,{}))
    assert sum(B for B,S in blocks)==W
    return h,k,marks,blocks,core
