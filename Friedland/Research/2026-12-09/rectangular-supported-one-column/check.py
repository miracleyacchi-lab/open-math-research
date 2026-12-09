"""Exact independent controls for the supported one-column lemma."""
from random import Random
def R(a,b,c):
    d=a+b+c-2; return (a*b*c+d-1)//d
def rank(M,p=101):
    M=[[v%p for v in row] for row in M]; h=0
    for j in range(len(M[0])):
        i=next((i for i in range(h,len(M)) if M[i][j]),None)
        if i is None:continue
        M[h],M[i]=M[i],M[h]; inv=pow(M[h][j],-1,p)
        M[h]=[(v*inv)%p for v in M[h]]
        for i in range(h+1,len(M)):
            t=M[i][j]
            if t:M[i]=[(v-t*w)%p for v,w in zip(M[i],M[h])]
        h+=1
        if h==len(M):break
    return h
def tangent(a,b,c,triples):
    M=[[0]*(len(triples)*(a+b+c)) for _ in range(a*b*c)]
    for t,(x,y,z) in enumerate(triples):
        offset=t*(a+b+c)
        for i in range(a):
            for j in range(b):
                for k in range(c):
                    u=(i*b+j)*c+k
                    M[u][offset+i]=y[j]*z[k]
                    M[u][offset+a+j]=x[i]*z[k]
                    M[u][offset+a+b+k]=x[i]*y[j]
    return M
for m in range(4,1500):
    assert R(4,m,m)==2*m-1
    assert R(4,m,m+1)==2*m
    assert 2*m-1<3*(m-1)
g=Random(20261209)
for attempt in range(1,200):
    old=[([g.randrange(101) for _ in range(3)],
          [g.randrange(101) for _ in range(4)],
          [g.randrange(101) for _ in range(5)]) for _ in range(6)]
    if rank(tangent(3,4,5,old))==60:break
else:raise AssertionError('base full rank absent')
lift=[(x,y,z+[0]) for x,y,z in old]+[([1,0,0],[1,0,0,0],[0,0,0,0,0,1])]
assert rank(tangent(3,4,6,lift))==72
print('PASS: a4 ceiling and no-go m4..1499; actual GF101 ranks 60/60 and 72/72; attempt',attempt)
