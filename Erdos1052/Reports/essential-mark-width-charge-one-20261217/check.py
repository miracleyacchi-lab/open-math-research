from fractions import Fraction as Q
from math import isqrt
from collections import deque

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
intervals=[(Q(5,3),Q(15,8),False),(Q(20,13),Q(25,16),False),(Q(80,57),Q(45,32),False),(Q(5,4),Q(85,64),True)]
def dfs(L,U,strict):
    seen=0
    def rec(x,w,P):
        nonlocal seen
        seen+=1
        assert not ((P>L if strict else P>=L) and P<U)
        if P>=U or P*Q(x,x-1)<=L: return
        k=2
        while P*Q(k*x,k*x-2)>L:
            for v in range(2-w):
                if k%5==0 and v==0:continue
                if v and k%5!=0:continue
                a=k//(5**v)
                if a>=2 and a&(a-1)==0:
                    y=k*x-1
                    if y!=5 and prime(y):rec(y,w+v,P*Q(y+1,y))
            k+=2
    for ell in range(3,10,2):
        if not prime(ell) or ell==5:continue
        z=ell+1;v=0
        while z%5==0:z//=5;v+=1
        if v<=1 and z>=2 and z&(z-1)==0 and Q(ell+1,ell-1)>L:
            rec(ell,v,Q(ell+1,ell))
    return seen
def bfs(L,U,strict):
    queue=deque()
    for v in (0,1):
        h=1
        while True:
            z=2**h*5**v-1;h+=1
            if z>=3 and Q(z+1,z-1)<=L:break
            if z>=3 and z!=5 and prime(z):queue.append(((z,),v))
    seen=0
    while queue:
        path,w=queue.popleft();x=path[-1];P=Q(1)
        for p in path:P*=Q(p+1,p)
        seen+=1
        assert not ((P>L if strict else P>=L) and P<U)
        if P>=U or P*Q(x,x-1)<=L:continue
        for v in range(2-w):
            h=1
            while True:
                k=2**h*5**v;h+=1;y=k*x-1
                if P*Q(y+1,y-1)<=L:break
                if y!=5 and prime(y):queue.append((path+(y,),w+v))
    return seen
for i,(L,U,strict) in enumerate(intervals):
    a=dfs(L,U,strict); b=bfs(L,U,strict); assert a==b,(i,a,b)
    print(f'case={i+1} L={L} U={U} strict_lower={strict} visited={a} PASS')
