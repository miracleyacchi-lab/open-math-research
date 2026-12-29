#!/usr/bin/env python3
"""Exact rank witness for Segre vector format (3,3,3,3,3), rank 22."""
P=101
MARKS=[[[1,0,0],[88,85,29],[46,24,85],[61,25,88],[82,73,16]],[[1,0,0],[91,4,68],[63,23,74],[7,87,10],[79,48,92]],[[1,0,0],[60,87,24],[87,49,55],[37,69,73],[12,83,10]],[[1,0,0],[45,78,58],[51,67,57],[9,72,58],[10,26,77]],[[1,0,0],[93,83,36],[15,85,69],[84,49,45],[75,64,86]],[[1,0,0],[71,83,77],[39,19,49],[52,28,34],[99,13,83]],[[1,0,0],[33,99,18],[97,99,88],[28,76,96],[16,1,22]],[[0,1,0],[65,98,68],[59,100,69],[18,85,44],[99,45,17]],[[0,1,0],[72,8,39],[17,33,63],[77,55,45],[50,76,12]],[[0,1,0],[86,26,70],[7,80,99],[23,15,93],[67,17,83]],[[0,1,0],[3,61,27],[29,81,39],[99,26,5],[85,12,14]],[[0,1,0],[86,59,92],[33,16,23],[65,15,72],[52,55,97]],[[0,1,0],[18,41,76],[53,26,31],[44,82,57],[60,60,85]],[[0,1,0],[31,29,67],[85,46,51],[76,99,6],[93,88,93]],[[0,0,1],[79,5,78],[21,15,42],[91,66,8],[19,59,43]],[[0,0,1],[53,63,59],[14,24,15],[21,27,51],[71,38,51]],[[0,0,1],[4,57,40],[21,28,91],[37,7,86],[69,2,66]],[[0,0,1],[44,43,55],[96,11,78],[2,76,98],[12,92,11]],[[0,0,1],[14,83,48],[60,36,30],[2,88,73],[1,57,6]],[[0,0,1],[98,35,52],[76,15,52],[69,74,88],[6,88,23]],[[0,0,1],[83,54,20],[45,18,23],[12,88,62],[22,57,59]],[[1,1,1],[74,29,12],[16,4,12],[89,14,75],[43,66,36]]]
def tensor(factors):
    a=[1]
    for f in factors:
        a=[(x*y)%P for x in a for y in f]
    return a
def tangent(factors):
    yield tensor(factors)
    for i,f in enumerate(factors):
        pivot=next(j for j,v in enumerate(f) if v%P)
        for j in range(len(f)):
            if j==pivot:continue
            ff=list(factors)
            ff[i]=[int(k==j) for k in range(len(f))]
            yield tensor(ff)
cols=[v for mark in MARKS for v in tangent(mark)]
assert len(cols)==242 and all(len(v)==243 for v in cols)
# First 242 rows, all 242 actual tangent columns.
A=[[cols[j][i] for j in range(242)] for i in range(242)]
det=1
for j in range(242):
    i=next((i for i in range(j,242) if A[i][j]),None)
    assert i is not None
    if i!=j:
        A[i],A[j]=A[j],A[i]
        det=-det
    z=A[j][j]
    det=det*z%P
    inv=pow(z,-1,P)
    for k in range(j,242):
        A[j][k]=A[j][k]*inv%P
    for i in range(j+1,242):
        r=A[i][j]
        if r:
            for k in range(j,242):
                A[i][k]=(A[i][k]-r*A[j][k])%P
assert det%P==90
print('N=243, s=22, D=11, first 242 rows/all columns determinant mod 101 = 90')
print('242 independent tangent generators over Q and C; nominal upper 242.')
