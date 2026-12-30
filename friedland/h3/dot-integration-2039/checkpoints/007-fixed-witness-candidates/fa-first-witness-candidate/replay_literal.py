#!/usr/bin/env python3
"""Independent numerical replay of literal Equations.lean, no proof claim."""
import json,sys
p=json.load(open(sys.argv[1]))
a,b,r,q,k=(p[x] for x in ('a','b','r','q','k'))
X,Y,W=p['X'],p['Y'],p['W']
def rep(s,v,z,n):
    v%=2**s
    x=0
    for j in range(n):
        if z&(1<<j):x^=v<<(j*s)
    return x

def row(u,v,w):return rep(b*a,rep(a,u,v,b),w,q)
def eq(z):
    if z<r*q:return row(X[z%r],Y[z%r],2**(z//r))
    t,h=divmod(z-r*q,a+b)
    if t>=q+k:return 0
    wt=2**t if t<q else W[t-q]
    if h<a:return row(2**h,Y[t],wt)
    return row(X[t],2**(h-a),wt)

D=a*b*q
assert p['D']==D and len(p['indices'])==D and len(set(p['indices']))==D
piv=[]
for j,z in enumerate(p['indices']):
    v=eq(z)
    for i in range(j):
        if (v>>i)&1:v^=piv[i]
    assert v%(2**(j+1))==2**j,(j,z)
    piv.append(v)
print(f'LITERAL equation reconstruction: all {D}/{D} selected rows have exact unique pivot, no Lean proof claim.')
