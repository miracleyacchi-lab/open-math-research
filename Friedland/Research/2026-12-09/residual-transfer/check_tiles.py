"""Exact ranks of all three growth tiles on the new coordinate sector."""
import numpy as np
from check_k1 import rank

def tile(a,b,t,da,db,p):
    A,B=a+da,b+db;Y=np.eye(A,dtype=np.int64);Z=np.eye(B,dtype=np.int64);P=np.eye(2,dtype=np.int64)
    coords=[(i,j,k) for i in range(2) for j in range(A) for k in range(B) if j>=a or k>=b]
    rows=[];count=0
    def row(x,y,z):rows.append([int(x[i]*y[j]*z[k]) for i,j,k in coords])
    def radial(y,z):
        nonlocal count;count+=1
        for x in P:row(x,y,z)
    for i in range(t):
        x=np.array([1,i+1],dtype=np.int64)
        for y in Y[a:]:row(x,y,Z[i])
        for z in Z[b:]:row(x,Y[i],z)
    def pair(v):return list(zip(v[::2],v[1::2]))
    if da==1 and db==0:
        assert t%2==0
        for j in range(t,b):radial(Y[a],Z[j])
        for i,j in pair(list(range(t))):radial(Y[a],Z[i]+Z[j])
    elif da==2 and db==0:
        assert t%2==1
        for ell in range(2):
            for j in range(t,b):radial(Y[a+ell],Z[j])
            for i,j in pair([i for i in range(t) if i!=ell]):radial(Y[a+ell],Z[i]+Z[j])
        radial(Y[a]+Y[a+1],Z[0]+Z[1])
    elif da==db==1:
        assert t%2==1
        for j in range(t+1,b):radial(Y[a],Z[j])
        radial(Y[a],Z[0]+Z[t])
        for i,j in pair(list(range(1,t))):radial(Y[a],Z[i]+Z[j])
        for j in range(t+1,a):radial(Y[j],Z[b])
        radial(Y[1]+Y[t],Z[b])
        for i,j in pair([i for i in range(t) if i!=1]):radial(Y[i]+Y[j],Z[b])
        radial(Y[a],Z[b]);radial(Y[a]+Y[t],Z[b]+Z[t])
    else:raise AssertionError('unsupported tile')
    assert count==A*B-a*b-t*(da+db)/2
    assert rank(np.array(rows,dtype=np.int64),p)==len(coords)

n=0
for t in range(2,10):
    for a in range(t+1,t+4):
        for b in range(a,a+3):
            for da,db in ([(1,0)] if t%2==0 else [(2,0),(1,1)]):
                for p in (1009,1013):tile(a,b,t,da,db,p);n+=1
print('GROWTH_TILE_PASS',n)
