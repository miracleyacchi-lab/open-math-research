from fractions import Fraction as F
def subsets(t):
 return [tuple(i for i in range(1,t) if mask>>(i-1)&1) for mask in range(1<<(t-1))]
def choose(t,a,d,n):
 u,q=divmod(n,t-1);s=t-q
 T=t*(t-1)//2
 for w in range(d%2,min(d,T)+1,2):
  h=(d-w)//2
  if h>T:continue
  if not u and q and h<s*(s-1)//2:continue
  for J in subsets(t):
   if sum(J)!=T-h or 1 not in J:continue
   for K in subsets(t):
    if sum(K)!=w or not set(K)<=set(J):continue
    if w and not all(any(sum(M)==z and set(M)<=set(J) for M in subsets(t)) for z in {(w-1)//2,(w+1)//2} if w%2) :continue
    if w and w%2==0 and not any(sum(M)==w//2 and set(M)<=set(J) for M in subsets(t)):continue
    # A groups used for full bridges, B unspent.
    # reserve small bridges and finite singleton units from the B groups; requires strictly positive slope after intermediate.
    # Each group may send one selected subset of its remaining stars to intermediate.
    # max capacity on each type (also require leftover positive unit slope)
    JA=tuple(x for x in J if x not in K)
    rate=F(a-t,t)
    va=rate/2 if w else 0;vb=rate-va
    for KA in subsets(t):
     if not set(KA)<=set(JA):continue
     for KB in subsets(t):
      if not set(KB)<=set(J):continue
      ka,kb=sum(KA),sum(KB)
      # upper capacity with strictly positive surplus, neither all units consumed (if kb=1 avoid filling both all)
      cap=va*ka+vb*kb
      if cap<=F(q,2):continue
      # leave fraction of all lists intact by using <100% each; then units survive from B.
      # Exact G1 single-star or G8 multi-star loss fraction.
      if q:
       A=a-s
       for KK in (KA,KB):
        k=sum(KK)
        if k==0:continue
        # use upper loss ratio per directed test
        for r in range(2,A+1):
         if len(KK)==1:
          loss= 2*k-min(3,k) if r==2 else max(0,2*k-(2*r-1))
          frac=F(loss,2*k)
         else:
          ell=max(KK)+1
          frac=F(max(0,2*ell-r)**2//4,ell*(ell-1))
         if A-r==0 and frac>0:break
         if A-r>0 and F(A-r)<=q*frac:break
        else:continue
        break
       else:
        return w,h,J,K,KA,KB
      else:return w,h,J,K,KA,KB
 return None
