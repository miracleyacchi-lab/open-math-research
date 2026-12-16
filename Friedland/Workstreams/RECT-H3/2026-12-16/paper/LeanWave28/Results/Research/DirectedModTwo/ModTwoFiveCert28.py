#!/usr/bin/env python3
"""Independent exact fixed corner checks, no search, no floating point."""
from fractions import Fraction
P=(
 ((1,1,1,1,0),(0,0,1,1,1)),
 ((1,1,0,0,1),(0,1,0,1,0)),
 ((1,0,1,1,1),(1,1,1,0,1)),
 ((1,0,0,1,0),(0,0,1,1,1)),
 ((1,1,1,1,1),(1,0,0,0,1)),
)
D=tuple((i,j) for i in range(5) for j in range(5) if i!=j and (i>=3 or j>=3))
def coeff(i,j):
    return i*j,-i-j,1
def row(i,j):
    return tuple(x[i]*y[j]*d for x,y in P for d in coeff(i,j))
M=tuple(row(i,j) for i,j in D)
def determinant(M):
    N=len(M)
    assert all(len(row)==N for row in M)
    A=[list(map(Fraction,r)) for r in M]
    curr=Fraction(1)
    for i in range(N):
        p=next((k for k in range(i,N) if A[k][i]),None)
        if p is None:
            return 0
        if p!=i:
            A[p],A[i]=A[i],A[p];curr=-curr
        x=A[i][i]
        curr*=x
        for k in range(i+1,N):
            y=A[k][i]/x
            A[k]=[u-y*v for u,v in zip(A[k],A[i])]
    assert curr.denominator==1
    return curr.numerator
def ext_row(axis,l,i,j):
    data=P[l][axis]
    return (0,)*(3*l)+tuple((data[i]-data[j])*u for u in coeff(i,j))+(0,)*(12-3*l)
if __name__=='__main__':
    d=determinant(tuple(row[:-1] for row in M))
    assert len(D)==14 and d==-4032
    print('5 actual 0/1 product factors; 14 ordered non-core cells')
    print(f'Determinant of columns 0..13: {d}')
    print(f'Residue mod 5: {d%5}')
    for a,l,i,j,expected in ((0,0,0,4,-1728),(1,0,0,3,864)):
        d=determinant(M+(ext_row(a,l,i,j),))
        assert d==expected
        print('extension axis (0=column,1=row), label, nodes, determinant:',a,(l,i,j,d))
