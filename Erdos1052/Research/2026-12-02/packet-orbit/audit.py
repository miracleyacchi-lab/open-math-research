"""Exact finite certificates for five-source packet rounding and orbit separation.
No floating-point or primality probabilities.  Python 3.10+ stdlib.
"""
from fractions import Fraction as F
from math import isqrt
import json

BITS=4096
S=1<<BITS

def log_interval(d):
    # ln((d+1)/(d-1)) = 2 sum 1/((2k+1)d^(2k+1)).
    # Integer truncation per term, geometric remainder < 1/S.
    den=d; k=0; low=0
    while den<=4*S:
        low+=(2*S)//((2*k+1)*den)
        den*=d*d; k+=1
    assert den>4*S and d>=3
    return low,low+k+1,k

def alpha_interval():
    l2,u2,k2=log_interval(3)
    l54,u54,k54=log_interval(9)
    lo=2*S+(S*l54)//u2
    hi=2*S+(S*u54+l2-1)//l2
    return lo,hi,(k2,k54)

AL,AU,terms=alpha_interval()

def primes(n):
    return [q for q in range(3,n+1,2) if all(q%d for d in range(3,isqrt(q)+1,2))]

def orbit(b,q,n):
    d=b*(q-1); out=[]
    for j in range(1,n+1):
        l,u=d*AL,d*AU
        # Entire interval fits in one unit interval, or leave undecided.
        if l//S!=u//S:out.append(None)
        else:out.append((l%S,u%S))
        d*=q
    return out

def distlow(A,B):
    # Circle metric triangle inequality from lower endpoints.
    a,c=A; b,d=B
    z=abs(a-b)
    return max(0,min(z,S-z)-(c-a)-(d-b))

def gap_lowers(b,q,n):
    # log2 Q_j = d_j alpha - x_j + x_(j+1), x_j=log2(1+5^-m).
    # 0 < x_j < 2*5^-m, upper-bounded in dyadic units.
    d=b*(q-1); m=b; out=[]
    for j in range(1,n+1):
        if m>=BITS: corr=1 # 2*5^-m < 1/S
        else:
            v=5**m; corr=(2*S+v-1)//v
        l=d*AL-corr; u=d*AU
        # If the ceiling is determined, its difference from u is a lower bound.
        if l//S==u//S and u%S:out.append(S-u%S)
        else:out.append(0)
        m*=q;d*=q
    return out

# Pure packet union lies outside fixed base; F_j > 1 and F(P)<2.
# Use rational upper bounds for logarithmic budget; first 3 values
# correspond to b=1,2,4. Each is <1 by exact power comparisons.
# log2(3/2)<3/5; log2(13/8)<3/4; log2(313/160)<1.
BUDGET={1:F(3,5),2:F(3,4),4:F(1)}
assert F(3,2)**5<2**3 and F(13,8)**4<2**3 and F(313,160)<2

# At most M nonpure q-power packets: sum of smallest N-M certified gaps.
def pure_bound(b,q,M,n=120):
    a=gap_lowers(b,q,n)
    budget=BUDGET[b]
    for N in range(M+1,n+1):
        v=sum(sorted(a[:N])[:N-M])
        if v*budget.denominator>=S*budget.numerator:
            return {'first_certified_N':N,'max_exponent':N-1,'lower_numerator':str(v),'budget':str(budget)}
    return {'status':'OPEN_WITHIN_RESOURCE_LIMIT'}

# At most m distinct packet charges: 2(m+1) disjoint groups, each m+1
# points separated by >=1/[2(m+1)], give total circle cost >=1.
def cluster_bound(b,q,m,n=220):
    a=orbit(b,q,n)
    k=m+1; den=2*k; need=den
    # Construct disjoint groups. Use an independently verifiable certificate,
    # not an assumption of normality/density of the orbit.
    unused=[j for j in range(n) if a[j] is not None]; groups=[]
    for seed in unused[:]:
        if seed not in unused:continue
        g=[seed]
        for j in unused:
            if j==seed:continue
            if all(distlow(a[j],a[i])*den>=S for i in g):
                g.append(j)
                if len(g)==k:break
        if len(g)==k:
            groups.append(sorted(i+1 for i in g));used=set(g);unused=[j for j in unused if j not in used]
            if len(groups)==need:
                N=max(max(g) for g in groups)
                assert len({i for g in groups for i in g})==need*k
                return {'first_certificate_N':N,'max_exponent':N-1,'separation':f'1/{den}','groups':groups}
    return {'status':'OPEN_WITHIN_RESOURCE_LIMIT'}

def main():
    rows=[]; qs=primes(97)
    for b in (1,2,4):
        for q in qs:
            rows.append({'b':b,'q':q,'bounded_mixed_packets':{str(M):pure_bound(b,q,M) for M in (0,1,2,4)},'distinct_charges':{str(m):cluster_bound(b,q,m) for m in (1,2,3,4)}})
    # independent check of log floor for small actual packets, using exact bit_length
    packet_controls=0
    for b in (1,2,4):
        for q in qs:
            m=b; d=b*(q-1)
            for j in range(1,5):
                if m*q>20000:break
                G=(5**(m*q)+1)//(5**m+1)
                assert G*(5**m+1)==5**(m*q)+1
                assert G.bit_length()>=1 and G%2==1
                # Verify lower gap by the exact rational ratio and Bernoulli bound
                # log2 x >= (x-1)/(x ln2) >= (x-1)/x; for controls use exact ceiling only.
                corr=(2*S+5**m-1)//5**m
                l,u=d*AL-corr,d*AU
                if l//S==u//S and u%S:
                    assert G.bit_length()==u//S+1
                    packet_controls+=1
                m*=q; d*=q
    out={'status':'PACKET_ORBIT_CERTIFICATES_GENERATED','bits':BITS,'alpha_lo':str(AL),'alpha_hi':str(AU),'series_terms':terms,'packet_ceiling_controls':packet_controls,'rows':rows}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
