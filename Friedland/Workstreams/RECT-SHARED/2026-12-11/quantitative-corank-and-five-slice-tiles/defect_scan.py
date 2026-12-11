"""Exact corank caps using the pinned actual-realization gates and primitive congruences."""
from math import gcd,lcm
from collections import Counter
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'third-arrow-block-pencil-repair'))
from bridge_repair import bound,gate as old_gate
sys.path.insert(0,str(root/'laurent-stride-repair-and-all-axis-planes'))
from laurent_gate import params,laurent,lower
sys.path.insert(0,str(root/'mixed-stride-extra-direction-and-largest-axis-triples'))
from mixed_stride_gate import mixed as oldmixed
sys.path.insert(0,str(root/'general-mixed-stride-negative-moments-and-four-blocks'))
from extended_gate import extgate,bridge
def best_cap(b,c):
    r,p,q,u,v=params(b,c);best=u*v
    for s in range(1,min((v+q-1)//q,r//u-2)+1):best=min(best,u*v-bound(u,p,v,q,s))
    for s in range(3,r//u-1):
        if (s-2)*u<p<=(s-1)*u and (s-2)*q<v<=(s-1)*q:
            z,_,_=lower(u,p,v,q,s,r//u-s-1);best=min(best,u*v-z)
    if 2*u<p<=3*u and 2*q<v<=3*q:
        k=p-2*u;l=v-2*q;d,h=divmod(u,k);e,j=divmod(q,l);H=k-h;J=l-j
        if d==e and min(h,H,j,J)>0:best=min(best,h*J-bridge(h,H,J,j,d+2))
    s=(p-1)//u+2
    if s>=4 and (s-2)*q<v<=(s-1)*q:
        k=p-(s-2)*u;l=v-(s-2)*q;d,h=divmod(u,k);e,j=divmod(q,l);H=k-h;J=l-j
        if d==e and min(h,H,j,J)>0:
            n=min(s+1,6,3+H//h);W=d*(s-3)+n-2
            best=min(best,h*J-bridge(h,H,J,j,W))
    return max(0,best-r)
def degree_cap(a,b,c,r,cap):
    sig=r*(a+b+c-2)-a*b*c;assert sig>=0 and r>c
    G=lcm(gcd(a,r),gcd(b,r),gcd(c,r))
    H=min(cap,*[(r-n)*(x+y-3)-sig for x,y,n in ((a,b,c),(a,c,b),(b,c,a))])
    for delta in range((H//G)*G,0,-G):
        good=True
        for x,y,n in ((a,b,c),(a,c,b),(b,c,a)):
            g=gcd(r,n);m=n//g
            top=x+y-2-(sig+delta+r-n-1)//(r-n)
            d0=(-delta//g*pow(r//g,-1,m))%m if m>1 else 0
            if (d0 or m)>top:good=False;break
        if good:return delta
    return 0
if __name__=='__main__':
    for B in (300,600):
        C=Counter()
        for b in range(5,B+1):
            for c in range(b+1,2*b-2):
                r,*_=params(b,c);D=best_cap(b,c)
                old=old_gate(b,c) or laurent(b,c)[0] or oldmixed(b,c) or extgate(b,c)[0]
                assert old==(D==0)
                G=lcm(gcd(3,r),gcd(b,r),gcd(c,r));DG=D//G*G;Z=degree_cap(3,b,c,r,DG)
                C['total']+=1;C['old_zero']+=D==0;C['gcd_zero']+=DG==0;C['degree_zero']+=Z==0
        print(B,dict(C))
