# Integer-only cross-multiplication check of the gap and packet estimates.
from math import gcd
from itertools import combinations
import json
c={'cross_gap_profiles':0,'unequal_profiles':0,'forced_equal_profiles':0,'fixed_r_ratios':0,'both_growing_ratios':0}
# Independent enumeration of rational fixtures: old components with smooth
# numerators, then their allowed increments on the 2^-A scale.
for A in range(2,45):
    m=1<<A
    for X in range(1,7):
        t=5**X; u=1<<(t.bit_length()-1)
        if m<u: continue
        d=gcd(t*m,u*(m+1)); v=t*m//d; n=u*(m+1)//d
        if not n<=v<2*n: continue
        # old component pair (fc=1, fi=v/n) or (fc=v/n, fi=1)
        for P,Q,J,L in [(1,1,v,n),(v,n,1,1)]:
            # fs = fc*(1+1/(4m)); this is below new whole availability
            # for B=A+2, because 1+1/(4m) < (1+1/m)/(1+1/(4m)).
            N=P*(4*m+1); D=Q*4*m
            assert N*J*u*(4*m+1)<D*L*t*4*m
            for K in (1,2,3,7):
                # R=fc or R=fs/(1+K/m) or fs/(1+K/(2m))
                for r,s in [(P,Q),(N*m,D*(m+K)),(N*2*m,D*(2*m+K)),(1,1)]:
                    g=gcd(r,s);r//=g;s//=g
                    if not r*D<N*s or N*s*m>r*D*(m+K):continue
                    c['cross_gap_profiles']+=1
                    E=abs(P*s-r*Q)
                    assert E*m<=r*K*Q
                    if E:
                        c['unequal_profiles']+=1
                        assert L<=2*r*K
                        assert abs(t*L*s-r*u*J)*m<=(r*K+2*s)*u*J
                    if m>4*u*r*K*(r*K+2*s):
                        assert E==0
                        c['forced_equal_profiles']+=1
for b in (1,2,4,8,16):
    for q,r in combinations((3,5,7,11,13,17,19),2):
        X=1<<(b*q);Y=1<<(b*r);Z=1<<(b*q*r)
        for U in (X,Y):
            # (1+1/U)/(1+1/Z) is strictly between 1 and 1+1/U
            assert (U+1)*Z>U*(Z+1)
            assert (U+1)*Z<(U+1)*(Z+1)
            c['fixed_r_ratios']+=1
        N=(X+1)*(Y+1)*Z;D=X*Y*(Z+1);V=min(X,Y)
        assert N>D and N*V<D*(V+3)
        c['both_growing_ratios']+=1
print(json.dumps(c,sort_keys=True,indent=2))
