from collections import Counter
from math import isqrt
from hashlib import sha256

# Fixed plateaux: evaluate E only once per (a,b,E), not at each c.
def T(a,L):
    return (isqrt((a+3)**2+8*(a-7)*L)-a-3)//2

def tag(a,L,E):
    j=1
    while j+1<a and (j+1)*(L-j)<=E:j+=1
    return E<=j*L

def rows():
    for a in range(25,48):
      for b in range(a,4*a):
        L=a+b-2; N=a*b*L
        c0=L+5;c1=min(2*L-6,(a-1)*(b-1)-1)
        if c0>c1:continue
        elo,ehi=N//(L+c1),N//(L+c0)
        assert elo>0
        Es={q*d for d in (a,b) for q in range((elo+d-1)//d,ehi//d+1)}
        for E in sorted(Es,reverse=True):
          lo=max(c0,N//(E+1)-L+1); hi=min(c1,N//E-L)
          if lo>hi:continue
          div='both' if E%a==0 and E%b==0 else 'a-only' if E%a==0 else 'b-only'
          if tag(a,L,E):
              yield (a,b,lo,hi,E,'positive',div)
          else:
              cap=L+T(a,L)
              if lo<=cap: yield (a,b,lo,min(hi,cap),E,'hall',div)
              if cap<hi: yield (a,b,max(lo,cap+1),hi,E,'paired',div)
R=list(rows())
P={(a,b,c,k,d) for a,b,lo,hi,e,k,d in R for c in range(lo,hi+1)}
assert len(P)==sum(hi-lo+1 for _,_,lo,hi,*_ in R)
C=count=Counter(); branches=Counter(); Q=set()
for a in range(25,48):
  for b in range(a,4*a):
    L=a+b-2; N=a*b*L; tmax=T(a,L)
    for c in range(L+5,2*L-5):
      if not b<c<(a-1)*(b-1):continue
      E=N//(L+c)
      t=c-L
      hallquad=t*(t+a+3)<=2*(a-7)*L
      assert hallquad==(t<=tmax)
      k='positive' if tag(a,L,E) else 'hall' if hallquad else 'paired'
      branches[k]+=1
      R0=(N//L)*c
      r=(R0+L+c-1)//(L+c)
      assert r==a*b-E
      av,bv=r%a==0,r%b==0
      if av or bv:
        d='both' if av and bv else 'a-only' if av else 'b-only'
        Q.add((a,b,c,k,d))
assert P==Q
for a,b,c,k,d in P:C[k,d]+=1
print('full branches',dict(branches))
for k in ('positive','hall','paired'):
    print(k, [C[k,d] for d in ('a-only','b-only','both')], sum(v for (k1,d),v in C.items() if k1==k))
print('formats',len(P),'nonempty plateau pieces',len(R),'max plateau length',max(h-l+1 for _,_,l,h,*_ in R))
print('interval row SHA256', sha256(''.join(','.join(map(str,t))+'\n' for t in R).encode()).hexdigest())
print('triples SHA256', sha256(''.join(f'{a},{b},{c}\n' for a,b,c,*_ in sorted(P)).encode()).hexdigest())
