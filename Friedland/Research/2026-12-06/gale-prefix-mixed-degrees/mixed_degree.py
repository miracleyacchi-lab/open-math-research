"""Mixed full/pure-arm multidegrees, simultaneous rounded arm-gain constraints."""
from math import gcd,lcm
from collections import Counter
from prefix import cap,refined,prefix,lower,minres

def div(u,v,r,L,K):
    return lcm(gcd(L,K),gcd(L,r,u),gcd(L,r,v))

def least_full(L,P,F,mod,blo,bhi):
    if bhi<blo:return None
    period=mod//gcd(P,mod) if P else 1
    best=None
    for b in range(blo,min(bhi,blo+period-1)+1):
        a=minres(L,F+P*b,mod,True)
        if a is not None:
            best=a if best is None else min(best,a)
            if best==1:break
    return best

def possible(u,v,d,L,K,F,span=3):
    S=u+v-2;D=S+d;r=u*v-D;P=r-L;n=L-K
    # The last rank gain in each exchangeable list is <= the mean gain
    # of ANY final j entries. Use j<=span; all such bounds are rigorous.
    qF=S+n
    for j in range(1,min(span,K)+1):
        c=cap(u,v,d+j,L-j,K-j)
        if c is not None:qF=min(qF,(c-F)//j)
    if P:
        qB=n
        for j in range(1,min(span,P)+1):
            c=cap(u,v,d+j,L,K)
            if c is not None:qB=min(qB,(c-F)//j)
        g=gcd(L,n);gb=div(u,v,r-1,L,K)
        # One removed pure arm leaves L full marks and r-1 total pairs.
        qB=next((x for x in range(qB//g*g,0,-g) if (F+x)%gb==0),0)
        if qB==0:return False # generic pure arms span ambient, so gain>0
    else:qB=0
    aU=least_full(L,P,F,u,int(P>=v),qB)
    aV=least_full(L,P,F,v,int(P>=u),qB)
    aN=minres(L,F,n,L>=u)
    if aU is None or aV is None or aN is None:return False
    gprev=div(u,v,r-1,L-1,K-1)
    gconv=div(u,v,r,L-1,K-1)
    cconv=cap(u,v,d,L-1,K-1);lconv=lower(u,v,d,L-1,K-1)
    assert cconv is not None
    hU=gcd(L-1,P,u);hV=gcd(L-1,P,v);hN=gcd(L-1,n)
    # The prior corank F+q is positive. The three pure arms together
    # span the full tangent modulo that prior span and share a nonzero line.
    for q in range(max(1,(aU+aV+aN+3)//2),qF+1):
        before=F+q
        if before%gprev:continue
        lowU=hU*((before+v*n*hU-1)//(v*n*hU))
        lowV=hV*((before+u*n*hV-1)//(u*n*hV))
        lowN=max(hN*((before+u*v*hN-1)//(u*v*hN)),before-cconv)
        U=hU*(min(u,q-aU)//hU);V=hV*(min(v,q-aV)//hV)
        N=min(n,q-aN,before-lconv)
        N=next((x for x in range(N//hN*hN,lowN-1,-hN) if (before-x)%gconv==0),-1)
        if U>=lowU and V>=lowV and N>=lowN and U+V+N>=q+2:return True
    return False

def combined(u,v,d,L,K,old=None):
    lo=lower(u,v,d,L,K)
    if old is None:old=cap(u,v,d,L,K)
    if old==lo:return old,old
    p=prefix(u,v,d,L,K,False)
    if not p:return lo,lo
    q=prefix(u,v,d,L,K,True)
    allowed=p&q
    old=max(allowed,default=lo)
    return old,max((F for F in allowed if possible(u,v,d,L,K,F)),default=lo)

def scan(U=10,V=42,perfect=False):
    C=Counter();ex=[]
    def apply(u,v,d,L,K,original=None):
        lo=lower(u,v,d,L,K);old,B=combined(u,v,d,L,K)
        C['formats']+=1;C['old_minimal']+=old==lo;C['new_minimal']+=B==lo;C['improved']+=B<old
        C['total_improved_vs_five_direction']+=B<cap(u,v,d,L,K)
        if B==lo<old and len(ex)<25:ex.append((u,v,d,L,K,old,B,lo,original))
        if original:
            n,r=original;G=lcm(gcd(r,u),gcd(r,v),gcd(r,n));b=r//L
            C['old_global_full']+=b*old<G;C['new_global_full']+=b*B<G
    for u in range(5 if perfect else 4,U+1):
     for v in range(u,V+1):
      S=u+v-2
      if perfect:
       for d in range(2,v-1):
        D=S+d;r=u*v-D
        if r*d%D:continue
        t=r*d//D;n=r-t
        if not v<=n<=(u-1)*(v-1):continue
        g=gcd(D,d);L,K=D//g,d//g
        if not u<L<=v or K==1:continue
        apply(u,v,d,L,K,(n,r))
      else:
       for L in range(u+1,v+1):
        for K in range(2,(L-1)//2+1):
         for d in {K*S//(L-K),(K*S+L-K-1)//(L-K)}:
          if 2<=d<=v-2:apply(u,v,d,L,K)
    print('perfect' if perfect else 'local',U,V,dict(C),'examples',ex,flush=True)
if __name__=='__main__':scan();scan(24,130,True)
