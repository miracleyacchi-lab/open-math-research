"""Exact integer audit for odd virtual-slot inequalities. Not a rank proof."""
def check(H=101):
    n=0
    for h in range(13,H+1,2):
        for K in range(h+2,2*h-2):
            D=K-h
            u=K//2; v=K-u
            if 2*u*v%h==1:
                assert D>=4
                u-=1; v+=1
            X=u*v; Y=K*(K-1)-2*X
            b=(2*X+h-1)//h; r=b*h-2*X
            assert v<b<=K-2 and 0<=r<=h-2 and h-r>=2
            m=2 if r else 0
            Q=2*Y+m*(h-r); B=(Q+h-1)//h
            assert K+2<=B<=2*K-3 and Q>=h*(2*v-2+m)
            assert 3*(2*u-4)>=B
            assert K*(K-1)*(h-2)-h*(2*(X-b)+Y+m-B)==h*B-Q
            for p in range(2,h+1):
                q=h-p
                for z in range(q+1):
                    t=q-z
                    # two valid bounds on the sum of class contributions
                    a=(K-z)*t*max(0,t-p+2)
                    c=(K-z)*max(0,v-p)*(t+1)
                    cost=2*(v-1)*z + m*q + p*t
                    assert h*(cost*(t+1)+min(a,c))<=q*Q*(t+1),(h,K,p,z)
                    n+=1
    print(n,'incidence-stratum inequalities checked')
if __name__=='__main__': check()
