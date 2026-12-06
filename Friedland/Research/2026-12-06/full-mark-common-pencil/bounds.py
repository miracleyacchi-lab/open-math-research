"""Exact integer arithmetic for the largest-axis t=1,d=1 family; no all-format inference."""
from math import gcd,lcm

def row(q,u,v,n):
    A=u-2*q;B=v-2*q;C=A+B
    assert q>=2 and 1<=A<=B and A<=2*q-1 and C<=n-1
    old=max(1,min(2*q+1,C,n-2))
    new=min(n-2,C-1,2*q+1+min(q,A-1)+min(q,B-1),(C+2*q+1)//2)
    return old,max(old,new)

def brute(q,u,v,n):
    A=u-2*q;B=v-2*q;C=A+B
    best=max(1,min(2*q+1,C,n-2))
    for m in range(2,min(n-2,C-1)+1):
        for a in range(max(1,C-m+2-B),min(A,C-m+1)+1):
            b=C-m+2-a
            R=2*q+1+min(q,a-1)+min(q,b-1)
            best=max(best,min(m,R))
    return best

def param(qmax):
    for q in range(2,qmax+1):
        for a in range(1,2*q):
            u=2*q+a
            for v in range(u,2*q+(4*q*(q-1)+2)//a+1):
                k,rem=divmod(u*v-2,q)
                n=k-u-v+2
                if rem or not v<=n<=min(u+v-2,(u-1)*(v-1)):continue
                s=n+u+v-2;r=n*q+1
                if (n*u*v+s-1)//s!=r:continue
                assert (u-q)*(v-q)-q*q-q*(n-2)-1==1
                yield q,u,v,n,r

def main():
    cnt=improve=extra=zeros=brutes=0;max_gain=0;max_ex=None
    for q,u,v,n,r in param(60):
        old,new=row(q,u,v,n);cnt+=1;improve+=new>old;extra+=new-old
        G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
        zeros+=(n-new)<G<=(n-old)
        if q<=12:
            assert new==brute(q,u,v,n),(q,u,v,n,old,new,brute(q,u,v,n));brutes+=1
        if new-old>max_gain:max_gain=new-old;max_ex=(q,u,v,n,r,old,new)
    print('q=2..60 parameterized critical t=1,d=1:',cnt,'improved same-axis gain',improve,'sum added gain',extra,'new zero after prior gcd rounding',zeros,'brute optimization checks',brutes,'max gain',max_gain,'example',max_ex)
    # Cross-check the algebraic parametrization by a differently enumerated critical box.
    expected=set()
    for u in range(3,51):
        for v in range(u,101):
            for n in range(v,min(160,(u-1)*(v-1))+1):
                s=u+v+n-2;r=(u*v*n+s-1)//s;q,t=divmod(r,n)
                if q>=2 and t==1 and (u-q)*(v-q)-q*q-q*(n-2)-1==1:
                    expected.add((q,u,v,n,r))
    actual={x for x in param(60) if x[1]<=50 and x[2]<=100 and x[3]<=160}
    assert actual==expected
    print('independent box exact set agreement',len(actual))
    for q in range(4,10001):
        n=2*q*q-q+2;u=2*q+1;v=n;r=q*n+1;s=n+u+v-2
        assert (n*u*v+s-1)//s==r and (u-q)*(v-q)-q*q-q*(n-2)-1==1
        old,new=row(q,u,v,n)
        assert old==2*q+1 and new==3*q+1
    print('symbolic family arithmetic corroboration q=4..10000 PASS (not a finite proof of the family)')
if __name__=='__main__':main()
