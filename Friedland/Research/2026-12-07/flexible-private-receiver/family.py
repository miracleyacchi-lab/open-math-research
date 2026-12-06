from prior import cd
for n in range(2,2002):
    d=6*n+1;a=d+1;b=d+3;S=a+b-2;D=S+d;r=a*b-D
    L,e=divmod(D,d);u=min(a-3,b-d-1);q,h=divmod(d-e,e)
    k=(r-3)//3;c=r-k;f=r-k*L;w=k-f;v=min(w,(b-L-1)//L);slack=k*D-r*d
    assert (r,L,e,u,f)==(d*d+d+1,3,2,2,3)
    assert q==(d-3)//2 and L+1+q*L>b
    assert slack>=w and 3*v==d-1
    assert a<=b<=c<=(a-1)*(b-1) and cd(a*b*c,S+c)==r
    # delta=1, q'=0: p=1, ell=2, B_1=3
    assert d-e-1 < v*max(0,cd(slack+1,w)+3-e)
    if n<5:print(n,(a,b,c,r),'old capacity',L+1+q*L,'b',b,'new',(0,d-e,f,w,v,slack))
print('2000 exact family arithmetic checks passed')
