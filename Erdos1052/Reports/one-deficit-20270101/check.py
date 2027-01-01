from math import prod,gcd
N=200000
F=[{} for _ in range(N+1)]
for p in range(2,N+1):
    if F[p]:continue
    t=p
    while t<=N:
        for n in range(t,N+1,t):
            F[n][p]=t
        t*=p
S=[prod(t+1 for t in row.values()) for row in F]
total=full=repairs=0
for n in range(2,N+1,2):
    g=gcd(S[n],2*n)
    D=2*n//g
    R=S[n]//g
    if R>=D or R%2==0 or D%2==0 or len(F[D])!=1 or gcd(R,n)!=1:continue
    s=next(iter(F[D]))
    t=F[n][s]
    h=t//D
    total+=1
    full+=h==1
    L=gcd(R,t+1)
    assert gcd(R,h*(D-R)+1)==L
    assert (h*(D-R)+1)%L==0
    assert ((t+1)//L-h*(R//L))*L==h*(D-R)+1
    moves=[]
    for p,v in F[n].items():
        x=v//p
        while x>1:
            m=n//v*x
            if S[m]==2*m:moves.append((p,x,m))
            x//=p
    expected=[(s,h,n//D)] if h>1 and R*(h+1)==t+1 else []
    assert moves==expected
    if moves:
        repairs+=1
        print(n,D,R,moves)
print('total, full, repairs:',total,full,repairs)
