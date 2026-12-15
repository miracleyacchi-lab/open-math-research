"""Exact finite arithmetic checks for the odd support-three allocation."""
def ck(n,s,b):
    a=n+2;L=b+n;r=n*b-s;E=2*b+s;k=(s+1)//2;c=(n*L-s-n*k)//2;N=b-s
    assert b<c<(a-1)*(b-1)
    assert 0<=r*L-c*E<L+c
    assert 2*c-r<=n*(n-k)
    q=max(0,(3*c-r-2*(n-1)+2*n-1)//(2*n))
    d0=(n-2)//2
    D=max(q,(s*q+d0-1)//d0)
    assert 2*s*q+D<=N*k and N-D-1>=n-1-k
    assert 3*c-r<=2*(n-1+n*q)
count=0
for n in range(5,222):
    for s in range(1,2*((n-2)//2),2):
        for b in [8*n**3,8*n**3+1,10**35+n]:
            ck(n,s,b);count+=1
        if s<=(n-2)//2:
            for b in [(7*s+3)*n,(7*s+3)*n+1]:
                ck(n,s,b);count+=1
print('odd offsets:',count,'exact arithmetic profiles PASS')
