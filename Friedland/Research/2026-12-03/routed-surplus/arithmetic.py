"""Integer regression of the family and the closed-cluster obstruction."""
from math import gcd

def family(a,b):
    s=a+b-2
    if a<7 or b<a or s%3 or s<18 or a*b%7:return None
    u=s//3;L=a*b//7-u;r=7*L;c=3*L
    D=a*b-r
    Q=lambda m:(a-m)*(b-m)-(r-m)
    assert b<=c<=(a-1)*(b-1) and r*(s+c)==a*b*c
    assert Q(2)==u+2 and Q(3)==6-2*u and D==7*u
    ell=2*u-6
    assert 0<=u-4 and 0<=u-2 and (u-4)+(u-2)==ell
    assert ell<=a+b-14 and ell<=r-7
    assert 2+4+(u-4)==u+2 and 2+2+(u-2)==u+2
    assert 2*u>u+2 # no one-destination routing using all perfect budget
    return (a,b,c,r)

def main():
    n=two=0
    for a in range(7,81):
        for b in range(a,301):
            f=family(a,b)
            if f:
                n+=1;two+=int(2*((a+b-2)//3)-6>b-7)
    for k in range(10001):
        a,b,c,r=7,11+44*k,12+68*k,33+187*k
        assert a<=b<=c<=(a-1)*(b-1)
        assert r*(a+b+c-2)==a*b*c
        g=gcd(r,c);assert r//g==11 and c//g==4
        assert r//g>a
    nperf=excluded=0;examples=[]
    for a in range(4,31):
        for b in range(a,51):
            for c in range(b,(a-1)*(b-1)+1):
                q=a+b+c-2
                r,rem=divmod(a*b*c,q)
                if rem:continue
                nperf+=1
                p=r//gcd(r,c)
                if p>a:
                    excluded+=1
                    if len(examples)<6:examples.append((a,b,c,r,p))
    print('FAMILY',n,'two_axis_needed_for_star',two)
    print('CLOSED_CLUSTER_OBSTRUCTION_FAMILY',10001)
    print('PERFECT_SCAN',nperf,'p_exceeds_short_axis',excluded,'examples',examples)
if __name__=='__main__':main()
