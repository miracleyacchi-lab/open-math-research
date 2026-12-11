from math import gcd
cnt=0
for d in range(4,31):
    if d%3==0: continue
    for N in range(5,505):
        if (d*N-2)%3:continue
        n=(d*N-2)//3
        if n<d:continue
        g=3*N-3;e=2*n+1;t=2*d*(N-1)+1;k=d*(N-1)-1;s=3
        b=g*e;c=N*t;r=d*g*N
        assert 5<=b<c<2*(b-1) and r*(b+c+1)-3*b*c==g*N < b+c+1
        assert r==(3*b*c+b+c)//(b+c+1) and 2*b*c%r
        assert k>=2 and k==n*s-d+1
        for xx,yy in [(b,c),(c,b)]:
            G=gcd(r,xx);assert (r//G)*(2*G*(xx+1)//(3*xx-r))//2<yy
        cnt+=1
assert cnt==2997
print("H2",cnt)
cnt=0
for n in range(9,10009,8):
    d=8;h=2;N=(5*n+3)//d;g=(3*n-11)//4;e=2*n+1;k=n*h-d;t=2*k+h
    b=g*e;c=N*t;r=d*g*N
    assert 4<=b<c<3*(b-1) and r*(b+c+2)-4*b*c==r<b+c+2 and 2*b*c%r
    assert r==(4*b*c+b+c+1)//(b+c+2)
    cnt+=1
assert cnt==1250
print("H3",cnt)
