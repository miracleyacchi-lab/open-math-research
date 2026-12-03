"""Arithmetic and independent weight checks for the impossibility theorem."""
from math import gcd,lcm,ceil
from random import Random
from itertools import product

def family(k):
    assert k>=2 and k%3
    j=4*k-2; a=4*k; mu=2*(2*k-1)**2+k; D=2*mu-1; n=2*k-3; q=8*k-3
    # b=0 mod k; n*c+1=0 mod q, c=(2k-1)b+mu.
    residue=(-(n*mu+1)*pow(n*(2*k-1),-1,q))%q
    x=(residue*pow(k,-1,q))%q
    b0=k*x; step=k*q; B=4*(mu+a)
    b0+=max(0,(B-b0+step-1)//step)*step
    return a,j,mu,D,n,b0,step

def params(k,t):
    a,j,mu,D,n,b0,step=family(k);b=b0+step*t;c=(2*k-1)*b+mu;r=j*b+1
    d=a+b+c-2;N=a*b*c;sigma=r*d-N;delta=1;S=sigma+delta
    al=(-pow(r,-1,a))%a;be=b-1;ga=(n*c+1)//D
    assert (n*c+1)%D==0 and 1<=al<a and ga>0
    assert 5<=a<=b<=c<=(a-1)*(b-1) and r==(N+d-1)//d
    assert r>=c+1 and sigma==a-2+mu and 0<=sigma<d
    assert lcm(gcd(a,r),gcd(b,r),gcd(c,r))==1
    for u,v in zip((a,b,c),(al,be,ga)):
        assert (r*v+1)%u==0 and 1<=v<=d-u-S
    for a1,b1,c1 in [(a,b,c),(b,a,c),(c,a,b)]:
        m=r//a1
        assert m<=min(b1,c1)
        assert (b1-m)*(c1-m)-r+m>=delta
    return (a,b,c,r,d,N,sigma,al,be,ga)

def weight_check(ds,r,delta,degs,trials=100):
    a,b,c=ds;d=sum(ds)-2;N=a*b*c;rho=N-delta;S=r*d-rho
    assert 0<rho<=r*d and all(g<=d-n-S for n,g in zip(ds,degs))
    rng=Random(743);count=0
    # Each local frame: radial at cheapest arm, n_i-1 extra directions in arm i.
    # Exact integer weighted counts; independent of the DP and actual matrix rank.
    for _ in range(trials):
        w=[tuple(rng.randrange(21) for _ in range(3)) for i in range(r)]
        cost=[]
        for ww in w:
            arm=[sum(ww)-v for v in ww]
            cost.append(min(arm))
            for n,v in zip(ds,arm):cost.extend([v]*(n-1))
        cost.sort()
        low=sum(cost[:rho]);target=sum(sum(x*y for x,y in zip(ww,degs)) for ww in w)
        assert low>=target
        count+=1
    return count

if __name__=='__main__':
    checks=0;axes=set()
    for k in range(2,252):
        if k%3==0:continue
        for t in range(60):params(k,t);checks+=1;axes.add(4*k)
    print('COPRIME_UNBOUNDED_FAMILY_ACCEPTED',checks,'DISTINCT_A',len(axes))
    for k in (2,4,5,7,8):print('FAMILY_SAMPLE',k,params(k,0))
    # Smaller fixed-a barrier family, so explicitly constructing cost multisets is cheap.
    ntests=0
    for t in range(1,9):
        b=5*t+1; ds=(4,b,b+3);r=2*b+1;al=(-pow(r,-1,4))%4
        deg=(al,b-1,(b+4)//5)
        assert all((r*g+1)%n==0 for n,g in zip(ds,deg))
        assert lcm(*(gcd(n,r) for n in ds))==1
        ntests+=weight_check(ds,r,1,deg,100)
    print('WEIGHT_LOWER_BOUND_ACCEPTED',ntests)
