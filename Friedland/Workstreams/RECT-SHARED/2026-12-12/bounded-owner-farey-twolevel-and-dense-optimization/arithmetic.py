from math import gcd
from collections import Counter
def ceildiv(n,d):return -(-n//d)
def brackets(n,d,H):
    G=gcd(n,d);n//=G;d//=G
    if d<=H:return (n,d),(n,d)
    p0,q0,p1,q1=0,1,1,0;nn,dd=n,d
    while True:
        a=nn//dd;q2=q0+a*q1
        if q2>H:break
        p0,q0,p1,q1=p1,q1,p0+a*p1,q2;nn,dd=dd,nn-a*dd
    k=(H-q0)//q1;u=(p0+k*p1,q0+k*q1);v=(p1,q1)
    if u[0]*v[1]>v[0]*u[1]:u,v=v,u
    assert u[1]*v[0]-u[0]*v[1]==1 and u[1]+v[1]>H
    return u,v
def farey(a,b,c,r):
    H=(a-1)*b-r-(a-3)
    if not 3<=H<=b or not c<r or 2*r>3*c:return False
    _,hi=brackets(c,r,H)
    return hi[0]*(b+H)<=hi[1]*(b+1)
def dense(a,b,c,r):
    h=(a-1)*b-r;w=a-1;k=r-c;delta=a-2
    f=[0]+[max(1,ceildiv(z*(c+z),k+w*z)) for z in range(1,delta+1)]
    D=[0]+[10**100]*h
    for i in range(1,h+1):D[i]=min(D[i-z]+f[z] for z in range(1,min(delta,i)+1))
    return D[h]<=b
def scan(a0,a1,B):
    C=Counter()
    for a in range(a0,a1+1):
        for b in range(max(a,5 if a==3 else a),B+1):
            for c in range(b+1,(a-1)*(b-1)):
                r=ceildiv(a*b*c,a+b+c-2)
                x=farey(a,b,c,r);y=dense(a,b,c,r) if a>3 else (2*b-r)*ceildiv(c+1,r-c+2)<=b
                C['all']+=1;C['farey']+=x;C['dense']+=y;C['union']+=x or y
    print(dict(C))
if __name__=='__main__':
    scan(3,3,1000);scan(4,8,50)
