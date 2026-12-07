from math import gcd, lcm
from random import Random


def parameters(s, m):
    d = s - 1
    N = s*d*d
    k = (N+m+d-1)//(m+d)
    r = s*(m-d)+k
    S = k*(m+d)-N
    A = d*d-k
    return d, k, r, S, A


def plan(s, m):
    d,k,r,S,A = parameters(s,m)
    assert s >= 100 and (s+1)//2 <= k <= 2*s
    W,H = m-d,d-1
    L = d//2
    assert r == (s*m*m+m+d-1)//(m+d)
    assert s*A == k*(W+H)-S and 0 <= S < m+d
    assert A >= 4*H and k <= d*d
    z = [k//s+int(i<k%s) for i in range(s)]
    assert sum(z)==k and max(z)<=2
    n = max(0,s-k)*(A%2)
    omega = W%2
    widths = [W//2,(W+1)//2]
    R = [[zi*(H+omega),zi*(H-omega)] if zi else [-(A%2)]*2 for zi in z]
    offenders = [i for i,zi in enumerate(z) if zi and (R[i][0]-A)%2]
    for j,i in enumerate(offenders):
        sg = 1 if j%2==0 else -1
        R[i][0] += sg
        R[i][1] -= sg
    eps = len(offenders)%2
    assert (n-S-eps)%2==0
    D = [[(A-ri[j])//2 for j in range(2)] for ri in R]
    actual = [[0,0] for i in z]
    for j,w in enumerate(widths):
        assert sum(di[j] for di in D)==k*w+(n-S+(-1 if j==0 else 1)*eps)//2
        excess = sum(di[j] for di in D)-k*w
        if excess>0:
            ids = [i for i,zi in enumerate(z) if zi==0 and A%2]
            assert excess<=len(ids)
            for i in ids[:excess]: D[i][j]-=1
        else:
            D[0][j]-=excess
        assert sum(di[j] for di in D)==k*w
        q3=2+w%2
        q2=(w-3*q3)//2
        assert w==2*q2+3*q3 and q2>0
        y=[di[j]%2 for di in D]
        upper=[2*q3+yi for yi in y]
        left=q3*k-sum(y)
        assert left>=0 and left%2==0 and q3*k<=sum(upper)
        for i in range(s):
            add=min(left,upper[i]-y[i]); y[i]+=add; left-=add
        assert left==0
        x=[(di[j]-3*yi)//2 for di,yi in zip(D,y)]
        assert sum(x)==q2*k and sum(y)==q3*k
        assert all(0<=xi<=q2*L and 0<=yi<=q3*L and 2*xi+3*yi==di[j] for xi,yi,di in zip(x,y,D))
        for i in range(s): actual[i][j]=max(0,A-4*x[i]-6*y[i])
    cap=0
    for zi,(R0,R1) in zip(z,actual):
        M=2*zi*H
        J=min(A,zi*(2*d-zi-1))
        cap+=max(0,R0+R1-M,R0-J,R1-J)
    assert cap==max(0,n-S)
    return cap


def scan():
    counts=[0]*8
    examples=[]
    for s in range(100,501):
        d=s-1; N=s*d*d
        remain=0
        for k in range((s+1)//2,2*s+1):
            lo=(N+k-1)//k-d
            hi=(N+k-2)//(k-1)-d-1
            assert lo>=2*s and lo<=hi
            _,kk,r,S,A=parameters(s,lo)
            assert kk==k and 0<=S<k
            assert parameters(s,hi)[1]==k and parameters(s,hi+1)[1]<k
            assert k>=max(0,s-k)
            cap=max(0,(s-k if k<s and A%2 else 0)-S)
            G=lcm(gcd(r,2*s),gcd(r,lo))
            counts[0]+=hi-lo+1
            counts[1]+=1
            counts[2]+=int(S==0)
            if cap==0: counts[3]+=1
            else:
                counts[4]+=1
                if cap<G: counts[5]+=1
                else:
                    counts[6]+=1; remain+=1
                    if len(examples)<5: examples.append((s,lo,k,S,cap,G))
                if S==0:
                    g=gcd(lo,d); u=lo//g
                    assert r%(u*u)==0 and gcd(r,lo)>=u>=d>cap
                    counts[7]+=1
        assert remain<=s//4
    print('s100..500 widths,plateaus,perfect,first_direct,first_positive_cap,first_closed_by_G,first_surviving,perfect_positive_cap:',*counts)
    print('first surviving examples (s,m,k,S,cap,G):',examples)
    rng=Random(20261207)
    cases=[]
    for s in (100,101,102,150,200,500):
        d=s-1; N=s*d*d
        for k in range((s+1)//2,2*s+1):
            m=(N+k-1)//k-d
            cases.append((s,m))
    for _ in range(1200):
        s=rng.randint(100,1000); d=s-1; N=s*d*d
        k=rng.randint((s+1)//2,2*s)
        lo=(N+k-1)//k-d; hi=(N+k-2)//(k-1)-d-1
        cases.append((s,rng.randint(lo,hi)))
    pos=odd=perfect=0
    for s,m in cases:
        cap=plan(s,m)
        d,k,r,S,A=parameters(s,m)
        pos+=int(cap>0); odd+=(m-d)%2; perfect+=int(S==0)
    print('explicit quota plans,positive_cap,odd_W,perfect:',len(cases),pos,odd,perfect)

if __name__=='__main__': scan()
