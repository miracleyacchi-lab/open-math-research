from math import gcd
for d in range(4,10004):
    b,c,r=12*d+4,15*d-5,20*d
    assert 5<=b<c<2*(b-1) and r*(b+c+1)-3*b*c==60<b+c+1
    assert d<=min(d+2,2*d-2) and 2*b*c%r and 3*b*c%r
for d in range(79,10079):
    b,c,r=35*d-7,65*d+26,91*d
    assert 4<=b<c<3*(b-1) and r*(b+c+2)-4*b*c==91*(d+8)<b+c+2
    assert d<=min(2*d-3,3*d+4) and 2*b*c%r and 3*b*c%r
cnt=0
for a in range(5,105):
    s=a-3
    for i in range(1,51):
        d=2*a*i+1
        if d<a+5: continue
        t=s*d-1;g=2*s;A=d*t;B=(s+1)*t-2;R=(s+1)*d-2
        D=gcd(A,B);assert D in (1,2) and R%D==0
        step=A//D;e0=(R//D)*pow(B//D,-1,step)%step
        e0+=max(0,(d*t-e0+step-1)//step)*step
        for j in (0,1,17,1000):
            e=e0+j*step;assert (B*e-R)%A==0
            N=(B*e-R)//A;q=d*N;p=d*g;b=g*e;c=N*t;r=d*g*N
            qa=(s-1)*e-1;pa=t;q0=q-qa;p0=p-pa
            n,m,l,k=2*e-q0,q0-e,2*t-p0,p0-t
            assert k==2 and t*n==2*e+d-1 and d<=min(n,l) and min(n,m,l,k)>=0
            assert m*k-n*l+d==1 and qa*t+pa*e+s*d-s*e*t==1
            assert a<=b<c<(a-1)*(b-1) and r*(a+b+c-2)-a*b*c==2*g*N<a+b+c-2
            cnt+=1
assert cnt==20000
print("40000 family arithmetic controls")
