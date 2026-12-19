"""Count Hall rosters using only floor differences and prefix bounds.
No edge matrix or per-receiver assignment is constructed. Not a Lean proof.
"""
import sys
from collections import Counter
from itertools import accumulate
from math import isqrt
sys.path.insert(0,sys.argv[1])
from hall_window import graph

def gates(a,b,t):
    M,K,d,e,X=graph(a,b,t)
    S=[m*di for m,di in zip(M,d)]
    Q=sum(S)
    slack=Q-sum(max(x,0) for x in X)
    if slack<0 or min(d)<=0 or min(M)<max(K) or min(e)<=0:
        return
    Z=[max(x,0)+(i+1)*slack//a-i*slack//a for i,x in enumerate(X)]
    assert sum(Z)==Q
    P=list(accumulate(S,initial=0))
    def lift(U,i):
        q,r=divmod(i,a)
        return U[r]+q*Q
    for h in (2,3):
        if any(m<(h-1)*(di+2) or min(e)*((m-h+1)//(di+1))<m for m,di in zip(M,d)):
            continue
        w=h-1
        for k in range(2,a-h+1):
            if any(sum(M[(g-k-i)%a] for i in range(h))+Z[g]
                   +(e[g]-1)*max(d[(g-k-i)%a] for i in range(h))>K[g]*e[g]
                   for g in range(a)):
                continue
            T=list(accumulate((Z[(i+k)%a] for i in range(a)),initial=0))
            delta=max(P[i]-lift(T,i+w) for i in range(a))
            if all(T[i]+delta<=P[i] for i in range(a)):
                yield h,k,delta

def rows():
    for a in range(25,48):
        for b in range(a,4*a):
            L=a+b-2
            tmax=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
            for t in range(5,tmax+1):
                E=a*b*L//(2*L+t)
                j=1
                while j+1<a and (j+1)*(L-j)<=E:
                    j+=1
                if E>j*L:
                    assert t<=L-6 and L+t<(a-1)*(b-1)
                    yield a,b,t

if __name__=='__main__':
    C=Counter()
    E=[]
    for a,b,t in rows():
        opts=list(gates(a,b,t))
        if not opts:
            E.append((a,b,t));continue
        h,k,delta=opts[0]
        C['first_h'+str(h)]+=1
        C['k2']+=any(k==2 for _,k,_ in opts)
        C['k2_or_k3']+=any(k in (2,3) for _,k,_ in opts)
        C['k2_or_k3_or_k4']+=any(k in (2,3,4) for _,k,_ in opts)
        if C['first_h'+str(h)]==1:
            print("first exemplar", a,b,a+b-2+t,h,k,delta)
    print(C)
    print("failures",len(E),E[:20])
