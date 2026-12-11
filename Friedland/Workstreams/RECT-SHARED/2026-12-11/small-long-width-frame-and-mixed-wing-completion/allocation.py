"""Exact arithmetic gate. Transcribed from executed arithmetic.py; direct rho=1 handling."""
from functools import lru_cache
from collections import deque,Counter
def r_of(b,c):return (3*b*c+b+c)//(b+c+1)
@lru_cache(None)
def dp(cost,M,C):
    D=[0]+[10**9]*C;Q=deque()
    for z in range(1,C+1):
        D[z]=min((D[z-e]+v for e,v in cost if e<=z),default=10**9)
        if M>=8:
            i=z-8
            if i>=0:
                while Q and D[Q[-1]]>=D[i]:Q.pop()
                Q.append(i)
            while Q and Q[0]<z-M:Q.popleft()
            if Q:D[z]=min(D[z],D[Q[0]]+1)
    return D
def gate(b,c,B):
    r=r_of(b,c);L=b+1;U=3*b-r;delta=U-L
    if delta==0:return True,True
    cost=tuple((e,(e*U+L-1)//L-e) for e in range(2,8))
    M=min(b-1,L//delta)
    return dp(cost,0,2*B)[c]<=r-c,dp(cost,M,2*B)[c]<=r-c
if __name__=='__main__':
    for B in (300,600):
        C=Counter()
        for b in range(14,B+1):
            for c in range(b+1,2*b-2):
                old,new=gate(b,c,B);r=r_of(b,c)
                C['all']+=1;C['old']+=old;C['new']+=new;C['added']+=new and not old;C['perfect_added']+=new and not old and r*(b+c+1)==3*b*c
        print(B,dict(C))
