"""Arithmetic and directed allocation checks for the size-three special bus."""
def test(n,b):
    a=n+2;L=n+b;c=(n*L-n-1)//2;r=n*b-1;E=2*b+1;N=b-1
    assert 4<=a<=b<c<(a-1)*(b-1)
    assert 0<=r*L-c*E<L+c and L<E<2*(L-1)
    q=max(0,(3*c-r-2*(n-1)+2*n-1)//(2*n))
    assert 3*q<=N
    assert 3*c-r<=2*(n-1+n*q)
    assert 2*c-r<=n*(n-1)
    # The exact worst-case capacity across k-subsets maximizes # low-loss sources contained.
    # Directly check the three boundary subset sizes in addition to the easy ranges.
    for k in (n-3,n-2,n-1):
        assert q*(n-4)+(N-q)*(k-1)>=k*(n-2)
    assert N*(n-1)-3*q>=N*(n-2)
for n in range(5,1005):
    for b in (9*n,9*n+1,9*n+2,30*n+1,10**80+100*n):
        test(n,b)
print('special bus: 5000 exact critical, Hall and residual-rank arithmetic profiles PASS')
