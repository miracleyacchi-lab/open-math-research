"""Pure largest-axis 2/3 optimum. Independent closed form and exhaustive control."""
def getr(b,c):return (3*b*c+b+c)//(b+c+1)
def pure_cap(b,c,r=None):
    if r is None:r=getr(b,c)
    assert 6<=b<c<2*(b-1)
    L=b+1;U=3*b-r;q=r-c
    assert L<=U and 2*U<3*L and 0<2*q<c
    f,d3=divmod(3*U,L);d2=2*(U-L)
    Q=c//3-(c//3-c)%2 if f==3 else c-2*q
    assert Q>=0 and 3*Q<=c and (c-3*Q)%2==0
    P=(c-3*Q)//2;K=q-(f-3)*Q;assert K>=0
    if d3>=d2:D=d3*max(Q-K,0)+d2*max(P-max(K-Q,0),0)
    else:D=d2*max(P-K,0)+d3*max(Q-max(K-P,0),0)
    return D,(P,Q,K,d2,d3,f)
def brute(b,c,r):
    L=b+1;U=3*b-r;f,d3=divmod(3*U,L);d2=2*(U-L);ans=10**100
    for Q in range(c%2,c//3+1,2):
        P=(c-3*Q)//2;K=r-2*P-f*Q;assert K>=0
        if d3>=d2:D=d3*max(Q-K,0)+d2*max(P-max(K-Q,0),0)
        else:D=d2*max(P-K,0)+d3*max(Q-max(K-P,0),0)
        ans=min(ans,D)
    return ans
if __name__=='__main__':
    for b in range(6,101):
        for c in range(b+1,2*b-2):
            r=getr(b,c);assert pure_cap(b,c,r)[0]==brute(b,c,r)
    for m in range(1001):
        b=12*m+8;c=15*m+9;r=20*m+12
        assert getr(b,c)==r and pure_cap(b,c,r)[0]==0
    print('exact arithmetic controls passed')
