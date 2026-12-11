"""Arithmetic reduction of perfect H2; no finite enumeration hypothesis."""
from math import gcd
from collections import Counter
def three_reduce(e,t,s,k):
    assert min(e,t)>=3 and gcd(e,t)==1 and 0<=s<e and 0<=k<t
    assert e*k+s*t==e*t-3
    while True:
        if e<t:e,t,s,k=t,e,k,s
        if e-t<3:break
        e,s=e-t,s-(t-k)
        assert e>=3 and 0<=s<e and e*k+s*t==e*t-3
    if s==0 or k==0:
        assert min(e,t)==3
        return 'independent-three',t
    assert e-t in (1,2)
    if e-t==1:
        assert t>=4 and s==3 and k==t-3
        return 'difference-one',t
    assert t>=5 and t%2 and s==(t+5)//2 and k==(t-3)//2
    return 'difference-two',t
def classify(b,c):
    r=(3*b*c+b+c)//(b+c+1)
    if r*(b+c+1)!=3*b*c:return None
    g=gcd(r,c);e=c//g;n=r//g;s=n-e
    assert 1<=2*s<e and gcd(e,s)==1 and (b+1)%e==0 and (3*b)%n==0
    if b==e-1:return 'adjacent'
    t0=(-pow(s,-1,e))%e
    if b%n==0:return 'one-owner-exact'
    if b>=n*t0:return 'one-owner-growth'
    t=3*b//n;k=t-(s*t+3)//e
    kind,seed=three_reduce(e,t,s,k)
    assert kind!='difference-one'
    return kind
if __name__=='__main__':
    C=Counter()
    for b in range(5,1001):
        for c in range(b+1,2*b-2):
            k=classify(b,c)
            if k:C[k]+=1
    print(dict(C))
