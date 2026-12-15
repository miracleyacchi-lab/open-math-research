def check(Y):
    a,b,c=2*Y+1,5*Y*Y-2*Y,(Y-1)*(5*Y*Y-1)
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    K=r-2*c
    P=c-K
    h=(P+K-1)//K
    u,v=divmod(L,Y)
    s=c-K*u
    assert 4<=a<=b<c<(a-1)*(b-1) and a*b-r==2*L+Y
    assert r*L-c*(2*L+Y)==0 and v==Y-1 and K==Y*(Y-1) and s==(Y-1)**2
    assert u>=5 and a>=Y+4 and L>=2*Y+8 and b>=8 and P>=2*K
    assert (a-3)*(b-3)>=2*h+3 and (a-2)*(b-5)>=2*h
    assert s*(Y-v+1)>K
    return [a,b,c,K,s]
print("First stress format:",check(4))
for Y in range(4,1001):
    check(Y)
print("997 exact arithmetic validations of the stress identities; no tangent-rank test.")
