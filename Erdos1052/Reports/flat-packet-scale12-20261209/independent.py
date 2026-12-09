"""Independent scale-12 arithmetic replay using intercepts and sets.
No import of check.py; no floating-point arithmetic.
"""
from math import gcd, lcm, prod
from bisect import bisect_left
from fractions import Fraction as F
P=(3,5,7,11,13); M=lcm(prod(P),2,4,6,10,12); T=12; B=2**T

def paths(m,t,mandatory=False):
    # m is a residue. Lift to a large representative; all tested divisors
    # are strictly smaller than the potential genuine prime labels/exponents.
    m+=M
    if gcd(m+t,prod(P))!=1:return set()
    if gcd(pow(2,m+t,prod(P))-1,prod(P))!=1:return set()
    if mandatory:
        if gcd(pow(2,m+2,prod(P))-3,prod(P))!=1:return set()
        pending=[(2,3,2**(T-1)+2**(T-2),2,True)]
    else:
        pending=[(t,1,2**(T-t),t,True)]
    out=set()
    while pending:
        z,c,v,j,initial=pending.pop();out.add((v,j))
        for zz in range(z+1,T+1,2):
            cc=c*2**(zz-z)+1
            if gcd(pow(2,m+zz,prod(P))-cc,prod(P))==1:
                still=initial and zz-z==1
                pending.append((zz,cc,v+2**(T-zz),zz if still else j,still))
    return out

def sumsets(groups):
    s={0}
    for g in groups:s={a+b for a in s for b in g if a+b<B}
    return s

def replay():
    for c in (0,1):
        total=eligible=surv=0;maxall=0;maxoutside=0;minrun=T
        for m in range(M):
            if m%4 or m%3!=c or m%5 not in (0,2,3):continue
            total+=1;first=paths(m,1,True)
            if not first:continue
            eligible+=1
            opts=[{v for v,j in paths(m,t)}|{0} for t in range(3,T,2)]
            other=sorted(sumsets(opts))
            maximum=-1
            for v,j in first:
                k=bisect_left(other,B-v)-1
                if k<0:continue
                w=v+other[k]
                maximum=max(maximum,w)
                if w>=B-7:
                    assert c==0 and m%60==0
                    minrun=min(minrun,j)
            if maximum<0:continue
            maxall=max(maxall,maximum)
            if m%60:maxoutside=max(maxoutside,maximum)
            surv+=maximum>=B-7
        print('independent',c,M,total,eligible,surv,maxoutside,minrun,maxall)
        if c==0:assert (total,eligible,surv,maxoutside,minrun,maxall)==(3003,2160,720,4086,9,4095)
        else:assert (total,eligible,surv,maxall)==(3003,2160,0,4019)

def endpoints():
    x=F(1,256)
    assert (1-x+x*x/4)*(1+x+2*x**3)<1
    assert (1-x+F(7,6)*x*x)*(1+x-2*x**3)>1
    z=F(1,65536);c=F(1,6144)
    assert (1-c)/(1-z)+z<1-c/2
    assert (1-c/2)/(1-z)<1-c/4
    assert c/4>2*z*z
    # Both bad residues, all equivalent integer exponents modulo 36.
    assert pow(2,36,37)==1
    assert (1+pow(2,8,37)*(pow(2,12,37)-1))%37==0
    assert (1+pow(2,2,37)*(pow(2,24,37)-1))%37==0
    print('independent endpoints PASS')

if __name__=='__main__':replay();endpoints();print('PASS')
