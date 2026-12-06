from scan import *
for n in range(1,2001):
    E=4*n;a=b=E*E//2;d=E+1
    S,D,r,L,e,u,q,h,B1,B=params(a,b,d)
    k=(E**3+E**2-5*E-4)//4;c=r-k
    f,w,v,slack=layout((S,D,r,L,e,u,q,h,B1,B),b,r,k,True)
    assert (S,D,L,e,q,h,B1)==(E**2-2,E**2+E-1,E-1,E,0,1,E-1)
    assert f==E*(2*E-5)//4 and w==(E-2)*(E*E+E+2)//4
    assert slack==E*(E**3-E**2-2*E+1)//4 and S+c-slack==E*E//4
    assert slack>=w and v>=1 and f>0 and L*u>=e
    assert a<=b<=c<=(a-1)*(b-1) and cd(a*b*c,S+c)==r
    z=(S,D,r,L,e,u,q,h,B1,B);lay=(f,w,v,slack)
    assert old_cap(z,lay)==f and new_cap(z,lay)==0
    if n<=3: print('E',E,'(a,b,c,r)',(a,b,c,r),'f,w,v,slack',lay)
print('2000 exact unbounded-family checks passed')
