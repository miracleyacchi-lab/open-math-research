from math import gcd,ceil
from itertools import combinations
import networkx as nx

def config(a,b,d,n,p):
    M=p-2; T=M*(b-1)-d
    if not(3<=p<=a and 1<=n<=b and 0<=T<=M*(b-n)):return None
    if b==n: Q=[M+1]*n
    else:
        z,rem=divmod(T,b-n)
        Q=[M+1]*n+[M+1-z-1]*rem+[M+1-z]*(b-n-rem)
    assert sum(Q)==b+M+d and min(Q)>=1
    # All directions at selected coordinates, cyclically distribute smaller supports.
    masks=[];pos=0
    for q in Q:
        masks.append(tuple((pos+j)%M for j in range(q-1)))
        pos=(pos+q-1)%M
    rows=[(a-p)//M+int(j<(a-p)%M) for j in range(M)]
    return Q,masks,rows

def flowbound(a,b,d,n,k,p,details=False):
    C=config(a,b,d,n,p)
    if C is None:return None
    Q,masks,rows=C;M=p-2
    N=[n-int(j<n) for j in range(b)]
    tau=[max(0,z-k) for z in N]
    ell=[max(0,(q-1)*z-q*k) for q,z in zip(Q,N)]
    E=sum(ell)
    if not E:return (0,0,C,None) if details else 0
    H=nx.DiGraph(); H.add_nodes_from(['s','t'])
    for j,e in enumerate(ell):
        if e:
            H.add_edge('s',('c',j),capacity=e)
            for m in masks[j]:
                if rows[m]:H.add_edge(('c',j),('d',m),capacity=tau[j])
    for m,rr in enumerate(rows):
        if rr:H.add_edge(('d',m),'t',capacity=k*rr)
    F,flow=nx.maximum_flow(H,'s','t')
    return (E,F,C,flow) if details else E-F

def find(a,b,d,n,k):
    for p in range(max(3,(d+b-2)//(b-1)+2),a+1):
        if n>1 and (p-2)*(n-1)>d:break
        C=config(a,b,d,n,p)
        if C is None:continue
        Q,_,_=C
        E=sum(max(0,(q-1)*(n-int(j<n))-k*q) for j,q in enumerate(Q))
        if E>k*(a-p):continue
        if flowbound(a,b,d,n,k,p)==0:return p
    return None

def scan():
    total=elig=success=multiple=nonmultiple=combined=0;cases=[];fail=[];extra=[]
    for a in range(5,17):
      for b in range(a,61):
       S=a+b-2
       for d in range(b-1,a*b-S-b+1):
        D=S+d;r=a*b-D;c=r*S//D
        if c<b:break
        if r*S%D:continue
        total+=1
        g=gcd(D,d);n=D//g;k=d//g
        if n>b:continue
        elig+=1
        p=find(a,b,d,n,k)
        if p is not None:
            success+=1; multiple+=int(d%(b-1)==0);nonmultiple+=int(d%(b-1)!=0)
            if d%(b-1) and len(cases)<20:cases.append((a,b,c,r,d,n,k,p))
        elif len(fail)<12:fail.append((a,b,c,r,d,n,k))
        assert r%n==0
        if p is not None:combined+=1
        else:
            sizes=[t for t in range(2,min(b,r)//n+1) if find(a,b,d,n*t,k*t) is not None]
            units=r//n;dp=[True]+[False]*units
            for j in range(1,units+1):dp[j]=any(t<=j and dp[j-t] for t in sizes)
            if dp[units]:
                combined+=1
                if len(extra)<12:extra.append((a,b,c,r,d,n,k,sizes))
    print('perfect all',total,'primitive batch <= b',elig,'full primitive batches',success,'multiples',multiple,'nonmultiples',nonmultiple)
    print('nonmultiple examples',cases);print('method failures',fail)
    print('allow all multiple batches <= b',combined,'extra over primitive',combined-success,'examples',extra)

if __name__=='__main__':scan()
