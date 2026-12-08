"""Exact source-reserved prefix packing and joint colour tail budget.
Companion base.py is previous disjoint-frontier replay. No global exponent or
prime bound is assumed; high-tail bound is mathematical. No H2 witnesses.
"""
import base as c
from fractions import Fraction as F
from functools import lru_cache
from math import prod,isqrt
import json,hashlib
# k>=20: ord_p(2)=2^(k+1) at the unique true root p supplying 3.
# Thus p>=2^21+1; its separate contribution is at most extra.
extra=1+F(1,2**21+1)
L=c.L
AERR=1+F(1,2**40); EERR=1+F(1,5**41)
@lru_cache(None)
def reserved_cap(R,m,mode):
    if mode==2: r=13; fixed=F(1)
    elif 2**m<313: r=157; fixed=F(314,313)
    else: r=313; fixed=F(1)
    if 3 not in R or r not in R:return F(0)
    R=tuple(p for p in R if p not in (3,r))
    return extra*fixed*c.pack(c.weights(R,m,True))/(1-c.leaf_tail(m,True))
def run_prefix(mode,levels):
    c.keep=lambda R,f,m,odd: f*reserved_cap(R,m,mode)>=L
    P,n,t=c.initial(8,True)
    result=[c.summary(P,8,n,t)]
    for m in levels:
        if not P:break
        P,n=c.extend(m,P,True);result.append(c.summary(P,m,n))
    return P,result
@lru_cache(None)
def tree(p):
    h,w,ch=c.row(p)
    S={p}
    for q in ch:
        T=tree(q);assert S.isdisjoint(T);S.update(T)
    return frozenset(S)
@lru_cache(None)
def tree_stats(p):
    S=tree(p)
    return prod(F(q+1,q) for q in S),sum(c.row(q)[0] for q in S),sum(c.row(q)[1] for q in S)
def all_packs(W):
    r=(len(W)-1).bit_length();W=W[:]
    for mask in range(1,len(W)):
        if mask.bit_count()>=2 and W[mask]<=prod(W[1<<i] for i in range(r) if mask>>i&1):W[mask]=F(1)
    @lru_cache(None)
    def dp(mask):
        if not mask:return F(1)
        bit=mask&-mask;best=W[bit]*dp(mask^bit);J=mask
        while J:
            if J&bit and J!=bit and W[J]>1:best=max(best,W[J]*dp(mask^J))
            J=(J-1)&mask
        return best
    return [dp(mask) for mask in range(1<<r)]
def independent_interval(L2,L5,A,B,z):
    lo=max(L2,(1-z)/B);hi=min(F(2)/L5,A/(1-z))
    return (lo,hi) if lo<=hi else None
def joint_intervals(I,A,B,z):
    """Outer enclosure of exact feasible phase; sqrt lower rounded at 2^-64."""
    if I is None:return []
    lo,hi=I
    # Outside (A,1/B) only one deficit is positive. In it use quadratic.
    if A>=1/B:return [I]
    D=(2-z)**2-4*A*B
    if D<=0:return [I]
    s=F(isqrt((D.numerator<<128)//D.denominator),1<<64)
    assert s*s<=D<(s+F(1,1<<64))**2
    r1=(2-z-s)/(2*B);r2=(2-z+s)/(2*B)
    # Open forbidden interval only where both deficits are positive.
    l=max(A,r1);r=min(1/B,r2)
    if l>=r:return [I]
    out=[]
    if lo<=min(hi,l):out.append((lo,min(hi,l)))
    if max(lo,r)<=hi:out.append((max(lo,r),hi))
    return out
def merge(intervals):
    out=[]
    for lo,hi in sorted(intervals):
        if out and lo<=out[-1][1]:out[-1]=(out[-1][0],max(hi,out[-1][1]))
        else:out.append((lo,hi))
    return out
def grid(intervals,k=20):
    n=1<<k;out=[]
    for lo,hi in intervals:
        out.append((F(lo.numerator*n//lo.denominator,n),F(-(-hi.numerator*n//hi.denominator),n)))
    return [[str(l),str(r)] for l,r in merge(out)]
def direct(T,A,B,z):return max(0,1-A/T)+max(0,1-B*T)<=z

def analyse(P,m):
    z=c.leaf_tail(m,True);allI=[];allJ=[];cnt=indcnt=jointcnt=0;H5fixed=6 # h(313)=1,h(157)=1,h(79)=4
    phases={x:F(5**x,1<<((5**x).bit_length()-1)) for x in range(1,101)}
    Y={x:(5**x).bit_length()-1 for x in phases}
    fives={x:set() for x in phases}; nposs=0
    for S,R,f in P:
        assert {3,313}<=set(R) and tree(313)=={313,157,79}
        R=tuple(p for p in R if p not in (3,313));r=len(R);full=(1<<r)-1
        packs=all_packs(c.weights(R,m,True));stats=[tree_stats(p) for p in R]
        fs=[F(1)]*(full+1);hs=[0]*(full+1);ws=[0]*(full+1)
        for j in range(1,full+1):
            b=j&-j;i=b.bit_length()-1;g,h,w=stats[i]
            fs[j]=fs[j^b]*g;hs[j]=hs[j^b]+h;ws[j]=ws[j^b]+w
        assert fs[full]*F(4,3)*F(320,313)==f
        alive=False
        for M2 in range(full+1):
            M5=full^M2;cnt+=1
            L2=F(4,3)*fs[M2];L5=F(320,313)*fs[M5]
            A=L2*extra*packs[M2]*AERR;B=L5*packs[M5]*EERR/2
            I=independent_interval(L2,L5,A,B,z)
            if I is None:continue
            indcnt+=1;allI.append(I)
            J=joint_intervals(I,A,B,z)
            if not J:continue
            alive=True;jointcnt+=1;allJ.extend(J)
            for x,T in phases.items():
                if x<ws[M2] or Y[x]<H5fixed+hs[M5]:continue
                if not I[0]<=T<=I[1] or not direct(T,A,B,z):continue
                rem=Y[x]-H5fixed-hs[M5]
                # High vertices >= Bcut+1; count <= remaining dyadic charge.
                # Bernoulli product bound used in exact rational form; no e cap.
                # Compare exact lower F5=2/[T(1+5^-e)] >=2/(T*EERR).
                if L5*(1+F(1,2**m+1))**rem < 2/(T*EERR):continue
                fives[x].add(tuple(sorted(S)))
        nposs+=alive
    return {'prefixes':len(P),'prefixes_with_colour':nposs,'colourings':cnt,'independent_colourings':indcnt,'joint_colourings':jointcnt,'independent_phase_grid':grid(merge(allI)),'joint_phase_grid':grid(merge(allJ)),'X_1_to_100_survivors':[x for x in phases if fives[x]],'X_survivor_prefix_counts':{x:len(fives[x]) for x in phases if fives[x]},'z':str(z)}
def main():
    P2,res2=run_prefix(2,(10,12)); P4,res4=run_prefix(4,(10,12))
    print(json.dumps({'status':'PASS_OPEN_H2','k_min':20,'e2':res2,'e4':res4,'e4_colour_analysis':analyse(P4,12)},indent=2,sort_keys=True))
if __name__=='__main__':main()
