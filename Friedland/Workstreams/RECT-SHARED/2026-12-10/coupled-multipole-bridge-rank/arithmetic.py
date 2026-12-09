"""Finite arithmetic comparisons of sufficient gates (not total coverage)."""
from bounds import gates
from collections import Counter
C=Counter();fam=0
for b in range(5,301):
    for c in range(b+1,2*b-2):
        old,new,_=gates(b,c);C[old,new]+=1
        r=(3*b*c+b+c)//(b+c+1)
        if r*(b+c+1)==3*b*c:
            C['perfect','old']+=old;C['perfect','new']+=new;C['perfect','union']+=old or new;C['perfect','total']+=1
print(C)
for H in range(2,101):
    for m in range(101):
        u=(2*H+3)*(2*m+1)+1;p=(2*H-1)*u//2;r=2*H*u;q=4*H*(2*m+1);b=p+u;c=r-q;v=r-2*q;n=H*q-v
        old,new,_=gates(b,c)
        assert r*(b+c+1)==3*b*c and 5<=b<c<2*(b-1) and new and (old==(m==0))
        assert n==4*H*m and q-2*n==4*H
        fam+=1
print('family',fam)
nchecks=0
for k in range(2,101):
    for s in range(2*k-1,2*k+30):
        delta=s-2*k+2;C=(k*delta+1)//2;n=2*k*(k-1)+(k*delta)//2;dd=n-2*k*(k-1)
        b0=max(2*k+s,C,(k-1)*s-C,(C-1)*(s+2*k-2)//(k*delta-2*(C-1))+1,C*(n+2*k-2)//dd+1)
        for b in [b0,b0+1,b0+10000]:
            c=b+s;a=2*k;r=(a*b*c+a+b+c-3)//(a+b+c-2)
            assert r==k*b+C and (k-1)*c<=r<=(k+1)*b and r<k*c and c<(a-1)*(b-1)
            assert (b-C)*n-(a-2)*r==dd*b-C*(n+a-2)>0
            nchecks+=1
print('even curve obstructions',nchecks)
