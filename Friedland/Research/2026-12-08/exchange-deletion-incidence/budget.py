def ceildiv(a,b): return (a+b-1)//b
def reserve(a): return a*a//128 if a>=100 else 1
def criteria(a,m,s):
    q=s//a;u=m-2*q;d=2+a%2
    return u>=0 and (2*(s-q)>=(m-q)*(m-q+1) or 2*(s-d*q)>=u*(m+1))
cases=0
for a in range(9,100):
    U=a//2+1;assert a-3-U>0
    T=ceildiv((a-2)*U,a-3-U)
    for m in range(a,max(a,T)):
        r=ceildiv(a*m*m,a+2*m-2);assert criteria(a,m,r-1);cases+=1
print('complete finite remainder',cases)
for c2,c1,c0 in [(9463,-609664,-294912),(29,-510,128)]:
    assert c2>0 and 200*c2+c1>0 and 10000*c2+100*c1+c0>0
    print('polynomial positive on a>=100:',c2,c1,c0)
controls=0
for a in list(range(9,151))+[200,257,501,1001]:
    for m in range(a,4*a+1):
        r=ceildiv(a*m*m,a+2*m-2);l=reserve(a)
        assert criteria(a,m,r-l) and 1<=l<=r-a+1 and 2*r<=a*m
        controls+=1
print('additional finite controls',controls)
