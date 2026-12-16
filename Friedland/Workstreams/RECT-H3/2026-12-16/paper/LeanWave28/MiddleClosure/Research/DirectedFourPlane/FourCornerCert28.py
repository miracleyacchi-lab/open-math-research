#!/usr/bin/env python3
"""Fixed integer support, independent finite field determinant replay."""
S=(((0, 1, 1, 1, 0, 0, 0), (1, 1, 1, 0, 0, 1, 0)), ((0, 1, 1, 0, 1, 0, 1), (1, 1, 1, 0, 1, 1, 0)), ((0, 0, 1, 0, 1, 0, 0), (1, 0, 0, 0, 1, 1, 0)), ((1, 1, 1, 0, 1, 1, 1), (1, 0, 0, 1, 1, 1, 0)), ((1, 0, 1, 1, 0, 0, 1), (0, 1, 1, 0, 1, 1, 1)), ((1, 1, 0, 1, 0, 1, 1), (0, 0, 1, 0, 1, 0, 1)), ((0, 1, 0, 0, 0, 1, 0), (1, 1, 0, 0, 1, 0, 0)), ((1, 0, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 1, 0)), ((1, 0, 1, 0, 0, 1, 1), (1, 0, 1, 1, 0, 0, 0)), ((0, 0, 0, 0, 1, 0, 1), (0, 1, 0, 0, 1, 0, 1)), ((0, 0, 0, 1, 0, 1, 0), (0, 0, 0, 0, 1, 1, 0)), ((1, 0, 0, 0, 1, 1, 1), (0, 0, 0, 1, 1, 1, 1)), ((1, 1, 1, 1, 0, 1, 0), (1, 0, 1, 1, 0, 1, 0)), ((1, 1, 1, 0, 1, 0, 0), (0, 1, 0, 1, 0, 1, 0)), ((1, 1, 0, 1, 1, 0, 1), (1, 0, 1, 1, 0, 1, 0)), ((0, 0, 0, 0, 1, 0, 1), (1, 0, 1, 1, 1, 0, 1)), ((1, 1, 0, 0, 1, 1, 1), (0, 1, 0, 1, 1, 0, 1)), ((1, 0, 0, 1, 1, 1, 1), (1, 1, 1, 1, 1, 0, 0)), ((0, 0, 1, 1, 1, 1, 1), (0, 1, 0, 0, 1, 1, 1)), ((1, 1, 0, 1, 1, 1, 0), (1, 0, 1, 0, 0, 1, 1)), ((1, 1, 0, 1, 1, 0, 1), (1, 0, 0, 0, 0, 0, 1)))
N=7
P=101
A=tuple((i,j) for i in range(N) for j in range(N) if i!=j)
F=tuple((i*j,-(i+j),1,0) for i,j in A)
G=tuple((0,i*j,-i-j,1) for i,j in A)
def mat(S):
    return [[x[i]*y[j]*v%P for x,y in S for v in s]
        for (i,j),f,g in zip(A,F,G) for s in (f,g)]
def check(S):
    M=mat(S)
    det=1
    for i in range(84):
        p=next((k for k in range(i,84) if M[k][i]),None)
        if p is None: return 0
        if p!=i:
            M[i],M[p]=M[p],M[i]
            det=-det
        v=M[i][i]
        det=det*v%P
        mi=pow(v,-1,P)
        for k in range(i+1,84):
            if M[k][i]:
                z=M[k][i]*mi%P
                M[k][i:]=[(u-z*v)%P for u,v in zip(M[k][i:],M[i][i:])]
    return det
if __name__=='__main__':
    assert len(S)==21 and all(all(len(z)==7 and set(z)<={0,1} for z in p) for p in S)
    d=check(S)
    assert len(A)==42 and d==32
    print("84×84 projected matrix, 21 genuine integer rank-one products")
    print("determinant mod 101 =",d)
