"""Arithmetic scan (not a count of novel results) and symbolic-family checks."""
from math import gcd
from collections import Counter

def ceildiv(a,b): return -(-a//b)

def params(a,b,c):
    r=ceildiv(a*b*c,a+b+c-2); n=gcd(r,c);k=c//n;T=r//n
    if k<2 or n<2:return None
    m,q=divmod(T,k);p=k-q
    if m<1 or not 0<q<k:return None
    x=max(0,ceildiv(2*T-a,k-1));y=max(0,ceildiv(2*T-b,k-1))
    d=(a-m)*(b-m)-(r-m);f=(a-m-1)*(b-m-1)-(r-m-1)
    D=p*d+q*f; E=p*m*(m-1)+q*m*(m+1)
    if min(d,f)<0:return None
    slack=r*(a+b+c-2)-a*b*c
    assert n*(E-D)==slack
    return r,k,n,T,m,p,q,x,y,d,f,D,E,slack

def family(v):
    assert v>=21 and v%2
    m=(5*v-1)//2;T=5*v;a=8*v;b=10*v-10;c=14*v-20;r=T*c//2
    x=2*v;y=10;d=m*(m-1)+(a+b-2)//2;f=m*(m+1)-(a+b-2)//2
    assert 3<=a<=b<=c<=(a-1)*(b-1)
    assert 2*r==T*c and r*(a+b+c-2)==a*b*c
    assert a==2*T-x and b==2*T-y and x+y<=m and min(d,f)>=x*y
    assert (a-m)*(b-m)-(r-m)==d and (a-m-1)*(b-m-1)-(r-m-1)==f
    assert d+f==m*(m-1)+m*(m+1) and r%2 and not (a%2 or b%2 or c%2)
    assert d+f>m*(m-1)+m*(m+1)-x*y
    return a,b,c,r,x,y,d,f

if __name__=='__main__':
    for v in range(21,20021,2):family(v)
    print('family 10000 exact arithmetic checks; first',family(21))
    cnt=Counter(); examples=[]
    for a in range(5,61):
      for b in range(a,61):
       for c in range(b,min(3*b,(a-1)*(b-1))+1):
        P=params(a,b,c)
        if P is None:continue
        r,k,n,T,m,p,q,x,y,d,f,D,E,slack=P; cnt['eligible_both_nonnegative']+=1
        old=a>=T+m+1 and b>=2*T and D<=E
        new=x+y<=m and min(d,f)>=x*y and D<=E
        if old:cnt['old_shelf']+=1
        if new:cnt['new_sunflower']+=1
        if new and not old:
            cnt['new_not_shelf']+=1
            if x and y:cnt['new_both_positive']+=1
            if slack==0:cnt['new_not_shelf_perfect']+=1
            if k==2 and D>E-x*y:
                cnt['previous_distinct_cell_capacity_impossible']+=1
                if len(examples)<10:examples.append((a,b,c,r,x,y,D,E,slack))
    print(dict(cnt));print('examples',examples)
