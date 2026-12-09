#!/usr/bin/env python3
"""Exact finite-field checks of the mixed diagonal border criterion."""
from itertools import product
import numpy as np
import random

def threshold(a,b,c,k):
    d=k-1; m=a-k
    return max(m*(b-d),m*(c-d),(m*(b+c-d)+1)//2)

def unit(n,i):
    return [int(j==i) for j in range(n)]

def construct(a,b,c,k,p):
    # Vandermonde links over all old C and B coordinates, C first.
    d=k-1; m=a-k
    assert b+c<p
    M=[[pow(j+1,i,p) for j in range(c+b)] for i in range(d)]
    new=[(unit(a,0),[0]*b+[1],[0]*c+[1])]
    for i in range(d):
        new.append((unit(a,i+1),M[i][c:]+[1],M[i][:c]+[1]))
    old=[]
    if c-b>=d:
        n=c-d
        for h in range(k,a):
            for j in range(n):
                old.append((unit(a,h),unit(b,j%b)+[0],unit(c,j)+[0]))
    else:
        n=(b+c-d)//2; odd=(b+c-d)%2
        for h in range(k,a):
            # C support is last c-n coordinates, with one coordinate exchanged
            # in the second member of each odd pair. B support is last b-n.
            excluded=list(range(n))
            if odd and (h-k)%2:
                excluded[-1]=n
            for j in range(n):
                old.append((unit(a,h),unit(b,j)+[0],unit(c,excluded[j])+[0]))
        if odd:
            for h in range(k,a,2):
                x=unit(a,h)
                if h+1<a: x[h+1]=1
                old.append((x,unit(b,n)+[0],unit(c,n)+[0]))
    assert len(old)==threshold(a,b,c,k)
    return old,new

def border(a,b,c,points,p):
    # rows indexed by actual boundary tensor coordinates, columns by three arms.
    coords=[(i,j,l) for i,j,l in product(range(a),range(b+1),range(c+1)) if j==b or l==c]
    i,j,l=map(np.array,zip(*coords)); cols=[]
    for x,y,z in points:
        x=np.array(x,dtype=np.int64);y=np.array(y,dtype=np.int64);z=np.array(z,dtype=np.int64)
        cols.extend((i==h)*y[j]*z[l] for h in range(a))
        cols.extend((j==h)*x[i]*z[l] for h in range(b+1))
        cols.extend((l==h)*x[i]*y[j] for h in range(c+1))
    return np.array(cols,dtype=np.int64).T%p

def rank(A,p):
    A=A.copy()%p; n,m=A.shape; row=0
    for col in range(m):
        pivot=np.flatnonzero(A[row:,col])
        if not len(pivot): continue
        k=row+int(pivot[0]);A[[row,k]]=A[[k,row]]
        A[row,col:]=A[row,col:]*pow(int(A[row,col]),-1,p)%p
        if row+1<n:
            A[row+1:,col:]=(A[row+1:,col:]-A[row+1:,col,None]*A[row,col:])%p
        row+=1
        if row==n: break
    return row

def scalar_rank(A,p):
    # Independent sparse dictionary elimination, processing actual columns.
    piv={}
    for col in A.T:
        v={i:int(x)%p for i,x in enumerate(col) if x%p}
        while v:
            i=min(v); x=v[i]
            if i not in piv:
                inv=pow(x,-1,p);piv[i]={j:y*inv%p for j,y in v.items()};break
            for j,y in piv[i].items():
                q=(v.get(j,0)-x*y)%p
                if q:v[j]=q
                else:v.pop(j,None)
    return len(piv)

def expect(a,b,c): return (a*b*c+a+b+c-3)//(a+b+c-2)

def main():
    good=bad=ind=0; rng=random.Random(812901)
    cases=[(a,b,c,k) for a in range(3,8) for b in range(a,a+2) for c in range(b,b+4) for k in range(1,a+1)]
    # chosen deterministic cross-section, includes parity repair and skew
    cases=cases[::3]+[(3,5,6,2),(4,4,5,2),(5,6,7,3),(6,7,8,3),(7,8,9,4),(6,8,8,4)]
    for p in [101,1009]:
        for a,b,c,k in cases:
            old,new=construct(a,b,c,k,p); A=border(a,b,c,old+new,p)
            target=a*(b+c+1); rr=rank(A,p)
            assert rr==target,(a,b,c,k,p,rr,target)
            good+=1
            if len(old)>0:
                # arbitrary old and arbitrary mixed fresh points one below threshold
                r=len(old)-1
                rand=lambda n:[rng.randrange(p) for _ in range(n)]
                P=[(rand(a),rand(b)+[0],rand(c)+[0]) for _ in range(r)]+[(rand(a),rand(b+1),rand(c+1)) for _ in range(k)]
                assert rank(border(a,b,c,P,p),p)<target
                bad+=1
            if a<=4 and b<=5:
                assert scalar_rank(A,p)==rr;ind+=1
    print('border full certificates',good,'below-threshold random negative controls',bad,'independent eliminations',ind)
    counts={}
    for a in range(3,31):
        yes=no=0; gaps={}
        for b in range(max(a,5),151):
            for c in range(b+1,min((a-1)*(b-1),b+51)):
                r=expect(a,b,c); k=expect(a,b+1,c+1)-r
                assert k>=0
                ok=k>=a or (k>0 and r>=threshold(a,b,c,k))
                if ok:yes+=1
                else:no+=1
                if a==3: assert k in (1,2) and ok==(k==2)
                gaps[k]=gaps.get(k,0)+1
        counts[a]=(yes,no,gaps)
    print('diagonal arithmetic (finite controls, not proof):')
    for a,v in counts.items():print(a,v)
    # independent replay old a=4 seed as original all-tangent matrix
    bits=['0011,1111,10001','1011,0101,10000','1001,0010,10101','0110,1110,01111','1110,1101,11001','0001,0011,10011','0100,0111,10111','1000,1111,01000']
    pts=[tuple(list(map(int,s)) for s in t.split(',')) for t in bits]
    cols=[]
    for x,y,z in pts:
        for h in range(4):cols.append([int(i==h)*y[j]*z[l] for i,j,l in product(range(4),range(4),range(5))])
        for h in range(4):cols.append([x[i]*int(j==h)*z[l] for i,j,l in product(range(4),range(4),range(5))])
        for h in range(5):cols.append([x[i]*y[j]*int(l==h) for i,j,l in product(range(4),range(4),range(5))])
    A=np.array(cols).T
    assert rank(A,2)==scalar_rank(A,2)==80
    print('old 4x4x5 GF2 original matrix',A.shape,'rank 80 two implementations')
if __name__=='__main__':main()
