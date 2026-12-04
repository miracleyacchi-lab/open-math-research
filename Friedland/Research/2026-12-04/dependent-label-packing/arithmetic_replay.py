from math import gcd
from collections import Counter

def ceil(a,b): return -(-a//b)
def budget(a,b,c):
    r=ceil(a*b*c,a+b+c-2); d,Q=divmod(r,a); P=a-Q
    X=b*c-r-d*(b+c-2)+d*(d-1)
    Y=b*c-r-(d+1)*(b+c-2)+d*(d+1)
    delta=r*(a+b+c-2)-a*b*c
    W=P*d*(d-1)//2+Q*d*(d+1)//2
    U=ceil(max(X,0),2); V=ceil(max(Y,0),2)
    if not (d>=2 and 0<Q<a and P*U+Q*V<=W): return
    slack=W-P*U-Q*V
    B=max(U,V)+ceil(slack,a)
    if min(P,Q)<B+d: return
    for l in range(1,b-2*d):
        H=b-d-l
        if c>=d+1+ceil(Q,l)+B and H*(c-d-1)-(H-1)*d>=(d+3)*B:
            return r,d,Q,l,B,delta

if __name__ == "__main__":
    N=Counter()
    for b in range(4,41):
        for c in range(b,61):
            for a in range(c,min((b-1)*(c-1),400)+1):
                N["scope"]+=1
                z=budget(a,b,c)
                if z:
                    r,d,Q,l,B,delta=z
                    N["sufficient"]+=1
                    N["gcd1"]+=gcd(a,Q)==1; N["perfect"]+=delta==0
                    N["all_axis_nondiv"]+=bool(r%b and r%c)
                    N["gcd1_all_axis_nondiv"]+=gcd(a,Q)==1 and bool(r%b and r%c)
                    N["d_ge_3"]+=d>=3
    print(N)
    for d in range(2,102):
        for k in range(1,21):
            Q=d*(d+1); M=2*Q+3; b=d*M; c=2*d+Q*M*k
            a=(M-1)*c-b+2-(d+1); r=a*d+Q
            assert b<=c<=a<=(b-1)*(c-1)
            assert gcd(a,Q)==1 and r%a and r%b and r%c
            assert budget(a,b,c)==(r,d,Q,1,d*(d-1)//2+1,Q*(b+c-2))
    print("2000 family arithmetic checks passed")
