"""Exact arithmetic only; not a test of geometry."""
from math import ceil

def cd(x,y):return -(-x//y)
def criteria(a,m):
    r=cd(a*m*m,a+2*m-2); L=2*m-2
    t2=max(2,cd(2*(m*m-r),L)); t3=max(3,cd(3*(m*m-r),L))
    old=new=False
    for q in range(a%2,a//3+1,2):
        p=(a-3*q)//2
        if p and t2>m:continue
        if p*t2+q*t3>r:continue
        if not q or t3<=m:old=True
        if not q or 3*t3<=4*m:new=True
    return old,new,r,t2,t3

if __name__=='__main__':
    counts=[0]*5; examples=[]; maxk=0
    for a in range(9,502,2):
        p=(a-3)//2
        for m in range(a,4*(a-2)+1):
            old,new,r,t2,t3=criteria(a,m);L=2*m-2
            T=2*r//a; U=3*r//a; k=r-p*T-U
            assert 2<=T<=m and m<=U and 3*U<=4*m
            assert 0<=k<=p
            d=p*max(0,2*(m*m-r)-T*L)+max(0,3*(m*m-r)-U*L)
            assert d<=k*L
            counts[0]+=1;counts[1]+=old;counts[2]+=new;counts[3]+=new and not old;counts[4]+=k==0
            maxk=max(maxk,k)
            if new and not old and m>a and len(examples)<12:examples.append((a,m,r,t2,t3))
    print('counts total,old,new,new_not_old,floor_k0:',counts)
    print('examples:',examples)
    print('max k:',maxk)
