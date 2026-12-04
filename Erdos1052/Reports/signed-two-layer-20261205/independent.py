from fractions import Fraction as F
import json
# Independent log enclosures using 5/4 and 3/2, not the direct log(5), log(6) series.
def bounds(r):
    N=80
    s=2*sum((r**(2*k+1)/F(2*k+1) for k in range(N)),F(0))
    return s,s+2*r**(2*N+1)/((2*N+1)*(1-r*r))
L=bounds(F(1,3)); U=bounds(F(1,9)); V=bounds(F(1,5))
a=(2+U[0]/L[1],2+U[1]/L[0]); m=(2+V[0]/L[1],2+V[1]/L[0])
p=6486051309356164;q=2793390253400937;M=2**48
k=(q*m[0]).numerator//(q*m[0]).denominator
assert k<q*m[0]<=q*m[1]<k+1
eta=min(q*m[0]-k,k+1-q*m[1])-M*max(abs(q*a[0]-p),abs(q*a[1]-p))
assert eta>F(1,100)
assert 100*q<2**58
# Check all possible b,w via direct divisibility, independent of stripping method.
hits=[];leaf=[];tested=0
for s in range(7,123,2):
    for eps in (-1,1):
        Q=2**s+eps*2**((s+1)//2)+1
        for b in range((5*s).bit_length()+1):
            if 5**b>5*s or Q%5**b or Q%5**(b+1)==0:continue
            for z in range(b,s+1):
                tested+=1
                if Q+5**b==6*5**z:hits.append((s,eps,b,z-b,Q//5**b))
                if Q+5**b==2*5**z:leaf.append((s,eps,b,z-b,Q//5**b))
assert hits==[(7,1,1,1,29)] and not leaf
print(json.dumps({'cf_p':p,'cf_q':q,'cutoff':123,'eta_gt_1_100':True,'direct_equation_checks':tested,'hits':hits,'leaf_hits':leaf},sort_keys=True))
