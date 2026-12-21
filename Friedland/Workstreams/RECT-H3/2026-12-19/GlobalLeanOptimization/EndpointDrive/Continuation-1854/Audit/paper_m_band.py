#!/usr/bin/env python3
"""External numeric-only Appendix M.2 reproduction on BAND (13,13,95).
No result from this script is a Lean proof. No existing witness is replayed."""
from math import gcd
import json
P=1000003
a,b,c,r = 13,13,95,135
L=a+b-2; E=a*b-r; d=E-L; N=E//gcd(E,d)
assert (a*b*c+L+c-1)//(L+c)==r and r*L//E==c
def stream():
    s=1
    while True:
        s=(1664525*s+1013904223)%(2**32)
        yield 1+(s//16)%(P-1)
G=stream()
def trans(xs):
    return [list(col) for col in zip(*xs)]
def kernel(M):
    M=[row[:] for row in M]
    w=len(M[0]); piv=[]
    for j in range(w):
        u=len(piv)
        v=next((i for i in range(u,len(M)) if M[i][j]),None)
        if v is None: continue
        M[u],M[v]=M[v],M[u]
        q=pow(M[u][j],-1,P)
        M[u]=[(q*x)%P for x in M[u]]
        for i in range(u+1,len(M)):
            q=M[i][j]
            if q: M[i]=[(x-q*y)%P for x,y in zip(M[i],M[u])]
        piv.append(j)
    ans=[]
    for j in range(w):
        if j in piv: continue
        x=[0]*w;x[j]=1
        for row,k in reversed(list(zip(M,piv))):
            x[k]=(-sum(row[j]*x[j] for j in range(k+1,w)))%P
        ans.append(x)
    return ans
I=[((v+j)%a,v) for j in range(a) for v in range(b)][:2*E]
XY=[([next(G) for _ in range(a)],[next(G) for _ in range(b)]) for _ in range(E)]
W=kernel([[(x[i]*y[j])%P for i,j in I] for x,y in XY])
assert len(W)==E
B=[]
for x,y in XY[:N]:
    two_arms=trans([[sum(u*y[j] for u,(ii,j) in zip(f,I) if ii==i)%P for i in range(a)]+
                    [sum(u*x[i] for u,(i,jj) in zip(f,I) if jj==j)%P for j in range(b)] for f in W])
    basis=kernel(two_arms); assert len(basis)==d
    B.append(basis)
checks=[]
for n in (N,r%N):
    k=(n*d+E-1)//E;m=E//d;t=E-m*d;q=max(0,n-k*m)
    C=[]
    for z in range(k):
        T=[col for u in B[z*m:min(n,(z+1)*m)] for col in u]
        A=kernel(T);assert len(A)==E-len(T)
        scale=[next(G) if max(i*d,z*t)<min((i+1)*d,(z+1)*t) else -next(G) for i in range(q)]
        for ell in A:
            C.append([(gam*sum(x*y for x,y in zip(ell,col)))%P if gam>0 else 0
                      for i,gam in enumerate(scale) for col in B[k*m+i]])
    rank=q*d-len(kernel(C))
    checks.append({'n':n,'k':k,'C_rows':len(C),'C_cols':q*d,'rank':rank})
print(json.dumps({'modulus':P,'eval_rows':len(XY),'eval_cols':len(I),'eval_rank':2*E-len(W),'arms':N,'each_arm_rank':E-d,'checks':checks},indent=2))
