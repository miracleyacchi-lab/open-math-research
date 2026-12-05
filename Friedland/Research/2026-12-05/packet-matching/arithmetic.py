"""Exact integer replay for repeated mixed clusters. No finite extrapolation."""
from math import gcd
from random import Random

def test(a,b,c,r,k,p,q,m):
    T=k*m+q;S=a+b-2; delta=a*b-r; n=c//k
    d0=(a-m)*(b-m)-(r-m); d1=(a-m-1)*(b-m-1)-(r-m-1)
    D=p*d0+q*d1; E=p*m*(m-1)+q*m*(m+1);slack=r*(S+c)-a*b*c
    assert p+q==k and c==k*n and r==T*n
    assert n*D+slack==n*E
    return D,E,d0,d1,slack

def family(p,q,m):
    k=p+q;T=k*m+q;a=2*T;j=(2-2*a)%k;b=a+j;c=(2*k-1)*b-a+2;r=T*(c//k)
    D,E,d0,d1,slack=test(a,b,c,r,k,p,q,m)
    assert 3<=a<=b<=c<=(a-1)*(b-1) and c>=2*k
    assert c<=r<=a*b-(a+b-2) and 0<d1<=d0
    assert D==E and slack==0 and a>=T+m+1 and b>=2*T
    assert r-2*T>=(k-1)*D
    return a,b,c,r,D,E

if __name__=='__main__':
    rng=Random(20261205)
    for _ in range(10000):
        p,q=rng.randint(1,120),rng.randint(1,120); m=4*(p+q)+4+rng.randrange(500)
        family(p,q,m)
    print('PASS 10000 exact family identities and sufficient inequalities')
    for p,q,m in [(1,2,16),(2,3,24),(3,4,32),(1,10,48)]:
        print('family',p,q,m,family(p,q,m))
    # Compare just this sufficient theorem, not proof rate/novelty.
    count=perfect=0; byk={};small=[];eligible=0
    for a in range(5,61):
        for b in range(a,81):
            S=a+b-2
            for c in range(b,min((a-1)*(b-1),400)+1):
                r=(a*b*c+S+c-1)//(S+c);k=c//gcd(c,r);T=r*k//c;m,q=divmod(T,k);p=k-q
                if not (3<=k<=8 and 1<=q<k and c>=2*k and m>=1 and r<=a*b-S):continue
                D,E,d0,d1,slack=test(a,b,c,r,k,p,q,m)
                if d1<=0:continue
                eligible+=1
                if D<=E and r-2*T>=(k-1)*D and a>=T+m+1 and b>=2*T:
                    count+=1;perfect+=int(slack==0);byk[k]=byk.get(k,0)+1
                    small.append((a*b*c,a,b,c,r,k,D,E))
    print('scan eligible',eligible,'shelf sufficient',count,'perfect',perfect,'cluster sizes',byk)
    print('small examples',sorted(small)[:10])
