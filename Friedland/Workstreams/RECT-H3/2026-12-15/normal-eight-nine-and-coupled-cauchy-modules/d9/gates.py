"""Coverage gate enumerator for d=9; uses exact integer arithmetic."""
from math import gcd,comb
D=9
BOUND=D*D-2*D-4
def gates(a,b):
    L=a+b-2
    E=L+D
    r=a*b-E
    m,s=divmod(E,D)
    if 2*L-2<=E<=2*L:
        return "boundary"
    if D>b-2:
        return None
    if s==0:
        return "one-row"
    if s==1 and m+D<=b:
        return "remainder-one"
    u=min(a-3,b-D-1)
    q,j=divmod(D-s,s)
    imax=min(m,(E-1)//(D+1))
    BB=m+(s-imax)//D if u==1 else m
    if m*u>=s and m+1+m*(q+(j>0))<=b and (j==0 or BB>=s+j-1):
        return "bilinear"
    g=gcd(D,s)
    v,q=D//g,s//g
    if a>=s+3 and m-1+v+q<=b and r-q>=v*m+min(comb(2*D,s),comb(v*s,s))-1:
        return "sparse"
    return None

def balanced_capacities(a,b,max_rows):
    E=a+b-2+D
    if D>b-2:
        return [0]*(max_rows+1)
    u=min(a-3,b-D-1)
    assert u>=1
    H=D+u
    cap=[0]
    for k in range(1,min(b,max_rows)+1):
        for n in range(min(b,k*E//D),-1,-1):
            m,j=divmod(n,k)
            B=(k-j)*min(H*m,E)+j*min(H*(m+1),E)
            if B>=D*n:
                cap.append(n)
                break
    dp=[0]
    for h in range(1,max_rows+1):
        dp.append(max(dp[h-k]+cap[k] for k in range(1,min(h,len(cap)-1)+1)))
    return dp

def grass_gate(a,b,c,D):
    E=a+b-2+D;r=a*b-E;h=r-c
    m,s=divmod(E,D)
    if not 2<=D<=b-2 or s==0:
        return False
    f=r-h*m
    if f<=0:
        return True
    u=min(a-3,b-D-1)
    q,j=divmod(D-s,s)
    if m+1+q*m>b or (q>0 and m*u<s):
        return False
    if j==0:
        return True
    w=h-f*(q+1)
    if w<=0:
        return False
    v=min(w,(b-m-1)//m-q)
    slack=h*E-r*D
    G=1
    for dim in (a,b,c):
        gg=gcd(r,dim);G=G*gg//gcd(G,gg)
    p=(G+f-1)//f;ell=(slack+G+w-1)//w
    if p>j or ell>s:
        return True
    for i in range(1,p+1):
        Bi=min(u*t+i*min(m,(E-(D+u)*t)//D) for t in range(m+1) if (D+u)*t<E)
        if i*(j-p)<v*max(0,ell+Bi-s):
            return True
    return False

def literal_cases():
    cases=[];before_dp=0
    for a in range(5,BOUND+1):
        for b in range(a,BOUND+1):
            if gates(a,b):
                continue
            L=a+b-2
            r=a*b-L-D
            cf=[c for c in range(b+1,(a-1)*(b-1)) if (a*b*c+L+c-1)//(L+c)==r]
            if not cf:
                continue
            before_dp+=len(cf)
            cap=balanced_capacities(a,b,r-min(cf))
            cases.extend((a,b,c) for c in cf if cap[r-c]<r and not grass_gate(a,b,c,D))
    return before_dp,cases

if __name__=="__main__":
    n,cases=literal_cases()
    print("before_dp",n,"after_dp",len(cases))
    print("max_a",max(a for a,b,c in cases),"max_b",max(b for a,b,c in cases))
    for row in cases:
        print(*row)
