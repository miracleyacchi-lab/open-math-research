"""Exact arithmetic controls for the two symbolic unbounded families."""
N=0
for H in range(2,102):
    for u in range(1,101):
        a=3+4*(H+1)*(H+2)*u;g=u*((H+1)*a-1);p=(H+1)*g;m=2*p;k=H*g;t=a-2
        r=p*t+k;L=a+m-2;D=L+m;d=2*a*m-t*L-2*r;sig=r*D-a*m*m
        assert sig==(2*H+1)*g and 0<=sig<D and H*(L-d)-d==2*H+1
        assert 2*d>L and d%2==1 and 1<=k<p and a<=m<=(a-1)*(m-1)
        s=2*((d+2*H-1)//(2*H));b0=m-s;r0=a*b0-(t*(a+b0-2)+d)//2
        assert s<=L-d and b0>2*a and d<=a+b0-2 and d<=(t-2)*(a+b0-2*t)
        assert r0>=(H+1)*t+H and r-r0==s*(a-(t+1)//2)+s//2
        q=t//2;E=a-q-1
        assert H<=min(q,E//2) and d<=s*H and b0>=t+1
        N+=1
print('odd-own family arithmetic',N)
N=0
for q in range(7,10007):
    a=2*q+1;t=2*q;g=q*q-1;p=(q+1)*g;m=2*p;k=q*g;r=q*(2*q+3)*g;L=a+m-2;D=L+m;d=2*a*m-t*L-2*r
    sig=r*D-a*m*m;assert d==2*q**3-4 and L-d==2*q*q+1
    assert sig==(q-1)*(q+1)*(q+4) and D-sig==3*q**3-q-1 and 0<=sig<D
    assert 2*d>L and 1<=k<p and a<=m<=(a-1)*(m-1)
    s=2*q*q;b0=m-s;r0=r-s*(q+1)
    assert d<=a+b0-2 and d<=(t-2)*(a+b0-2*t) and r0==q*(q+1)**2*(2*q-3)
    assert r0>=(q+1)*t+q+2 and d<=2*b0-t-4 and b0>=t+2
    assert d<=s*q and (L-d)*((q+1)//2)<d
    N+=1
print('alternating-pivot family arithmetic',N)
