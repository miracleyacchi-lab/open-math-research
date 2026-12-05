"""Independent exact integer check of family, packing, and unbounded-order obstruction."""
def family(z,w):
    C=z*(z-1);v=z-1+C*w;n=z*v
    a=z*(n+1);b=z*n*n-n+v;S=a+b-2
    delta=(n+1)*(z*z*n-z+1);c=(n-1)*S;r=(n-1)*delta
    p=z*c-r;q=c-p;d=S-2*z+3
    L=z*C*(1+z*w)**2+z*(1+z*w)-1-(z-1)*w
    assert ab(a,b)==n*delta and delta==z*S-C+1 and r*(S+c)==a*b*c
    assert 3<=a<=b<=c<=(a-1)*(b-1) and c<=r<=a*b-S
    assert r==(a*b*c+S+c-1)//(S+c)
    H=lambda t:(a-t)*(b-t)-(r-t)
    assert H(z)==1 and H(z-1)==d==C*L and d>0 and L>=1
    assert p==(n-1)*(C-1) and q==(n-1)*(S-C+1) and q>p*L
    assert a-z+1>=z and z*L<=b-z+1
    assert a>=z*(C+1) and q>C
    assert p*(z-1)*(z-2)+(q-p*L)*C==q
    assert q>(p+1)*C
    K=2*z-5;T=(K//2)*(K//2+1)
    assert T+K-1<=C and q>(p+1)*T+(K-1)*p
    return a,b,c,r,p,q,d,L,C,2*(z-2)
def ab(a,b):return a*b
if __name__=='__main__':
    count=0
    for z in range(3,203):
        for w in range(100):family(z,w);count+=1
    for z in range(3,8):print('z',z,'w 0',family(z,0))
    print('PASS',count,'family, capacity, shelf, and obstruction identities')
