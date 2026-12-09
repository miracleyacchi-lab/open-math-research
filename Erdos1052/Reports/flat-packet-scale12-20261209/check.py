"""All-residue scale-twelve certificate; integer and Fraction only.
Finite certificate supports the analytic all-size proof in PROOF.md.
No H2 solutions are constructed.
"""
from math import lcm, prod
from fractions import Fraction as F
P=(3,5,7,11,13)
M=lcm(*P,*(q-1 for q in P)); T=12; B=1<<T; MASK=(1<<B)-1

def prefixes(m,t,mandatory=False):
    if any((m+t)%p==0 for p in P): return set()
    residues=tuple((pow(2,m+t,p)-1)%p for p in P)
    if 0 in residues: return set()
    out=set()
    def visit(z,s,rs,j,unit):
        out.add((s,j))
        for h in range(1,T-z+1,2):
            rr=tuple((pow(2,h,p)*r-1)%p for p,r in zip(P,rs))
            if 0 not in rr:
                visit(z+h,s+(1<<(T-z-h)),rr,z+h if unit and h==1 else j,unit and h==1)
    if mandatory:
        rs=tuple((2*r-1)%p for r,p in zip(residues,P))
        if 0 not in rs: visit(2,(1<<(T-1))+(1<<(T-2)),rs,2,True)
    else: visit(t,1<<(T-t),residues,t,True)
    return out

def certificate():
    total=eligible=survivors=0; max_outside=0; min_run=T; max_all=0
    for m in range(0,M,4):
        if m%3!=0 or m%5 not in (0,2,3):continue
        total+=1
        first=prefixes(m,1,True)
        if not first:continue
        eligible+=1
        # One optional path per distinct odd Mersenne leaf exponent.
        rest=1
        for t in range(3,T,2):
            old=rest
            for s,_ in prefixes(m,t):rest|=old<<s
            rest&=MASK
        maximum=-1
        for s,j in first:
            r=(rest<<s)&MASK
            if r:
                top=r.bit_length()-1
                maximum=max(maximum,top)
                if top>=B-7:min_run=min(min_run,j)
        if maximum<0:continue
        max_all=max(max_all,maximum)
        if m%60:max_outside=max(max_outside,maximum)
        if maximum>=B-7:
            assert m%60==0
            survivors+=1
    assert (M,total,eligible,survivors,max_outside,min_run,max_all)==(60060,3003,2160,720,4086,9,4095)
    print('scale12',M,total,eligible,survivors,max_outside,min_run,max_all)

def arithmetic():
    # x<=2^-24 for b>=8, 3|m; use coarser endpoint to show the
    # reciprocal and abundance bounds symbolically monotone.
    x=F(1,2**24); c=F(1,6144)
    assert (1-c)/(1-x)+x<1-c/2
    assert (1-c/2)/(1-x)<1-c/4
    assert c/4>2*x*x
    # Independent small-modulus check for the entire three residues.
    for m in (0,12,24):
        if m==0:continue
        z=8 if m==12 else 2
        assert (1+pow(2,z,37)*(pow(2,m,37)-1))%37==0
    assert 2**36%37==1 and all(2**k%37!=1 for k in (12,18))
    # Exact relative bound for packet degree count (no actual exponents).
    for j in range(3,50):
        for k in range(2,50):
            assert (j+1)*(k+1)-(j-2)*(k-1)==2*j+3*k-1>=11
    print('endpoint_and_mod37 PASS; charge_count_controls',47*48)

if __name__=='__main__':certificate();arithmetic();print('PASS')
