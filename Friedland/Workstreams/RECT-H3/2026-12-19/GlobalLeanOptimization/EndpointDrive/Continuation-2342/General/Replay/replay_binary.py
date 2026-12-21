#!/usr/bin/env python3
'''Recreate and cross-check each binary right inverse; the Lean proof depends
on none of this Python implementation, just the kernel-checked data.'''
import re
from pathlib import Path

POINTS = {
    (4, 4, 6): [(6, 2, 57), (13, 4, 56), (10, 13, 9), (15, 5, 54), (2, 9, 23), (1, 10, 26), (3, 1, 62), (9, 11, 60)],
    (4, 4, 7): [(6, 6, 6), (10, 2, 18), (12, 9, 83), (3, 10, 12), (9, 4, 119), (1, 13, 92), (15, 1, 17), (11, 5, 28), (8, 11, 47)],
    (4, 4, 8): [(13, 2, 134), (1, 11, 30), (9, 13, 1), (14, 15, 136), (2, 12, 210), (12, 14, 92), (15, 1, 248), (11, 9, 189), (8, 4, 245), (10, 10, 5)],
    (4, 5, 7): [[12, 2, 67], [1, 3, 28], [8, 15, 125], [7, 18, 99], [6, 11, 122], [2, 19, 105], [5, 13, 115], [14, 21, 46], [4, 10, 123], [13, 6, 118]],
    (4, 5, 8): [[2, 18, 142], [14, 6, 131], [7, 13, 36], [3, 4, 50], [8, 1, 109], [1, 23, 90], [9, 24, 198], [4, 20, 178], [13, 26, 193], [6, 8, 94], [5, 17, 130]],
    (4, 5, 10): [[6, 26, 869], [13, 5, 513], [10, 18, 490], [14, 12, 245], [11, 23, 75], [1, 1, 828], [15, 8, 991], [2, 14, 707], [9, 29, 995], [12, 25, 45], [7, 20, 728], [5, 16, 747]],
    (4, 5, 11): [[10, 29, 1798], [15, 10, 1970], [4, 13, 772], [14, 18, 472], [8, 20, 1759], [7, 8, 24], [9, 30, 1333], [3, 11, 358], [12, 2, 346], [5, 17, 1781], [1, 9, 1824], [13, 4, 1491], [11, 19, 1445]],
    (4, 6, 8): [[7, 33, 246], [5, 11, 61], [11, 29, 86], [14, 25, 85], [12, 36, 245], [2, 43, 112], [10, 1, 170], [3, 54, 161], [13, 2, 207], [15, 56, 42], [9, 9, 78], [8, 30, 173]],
    (4, 6, 9): [[10, 28, 42], [5, 27, 4], [4, 45, 276], [1, 18, 64], [15, 1, 397], [9, 12, 488], [3, 9, 388], [12, 51, 138], [14, 50, 391], [2, 22, 199], [8, 39, 260], [7, 15, 332], [6, 3, 92]],
    (4, 6, 11): [[12, 30, 1342], [3, 44, 1170], [2, 25, 1840], [4, 61, 57], [14, 31, 151], [15, 21, 1822], [1, 49, 1792], [6, 16, 319], [13, 56, 411], [9, 7, 473], [10, 26, 1451], [11, 8, 1317], [5, 13, 1386], [7, 58, 1001]],
    (4, 6, 13): [[1, 28, 6605], [2, 58, 1727], [3, 18, 1], [4, 15, 2], [5, 52, 4], [6, 40, 8], [7, 47, 16], [8, 39, 32], [9, 29, 64], [10, 5, 128], [11, 33, 256], [12, 2, 512], [13, 11, 1024], [14, 12, 2048], [15, 32, 4096]],
    (4, 6, 14): [[1, 44, 14175], [2, 30, 14585], [3, 60, 1], [4, 6, 2], [5, 58, 4], [6, 12, 8], [7, 62, 16], [8, 59, 32], [9, 36, 64], [10, 29, 128], [11, 39, 256], [12, 20, 512], [13, 4, 1024], [14, 49, 2048], [15, 5, 4096], [1, 45, 8192]],
}


def inverse(a,b,c,pts):
    # Row order ((i*b+j)*c+k), arm order t(u,v,w).
    n=a*b*c
    r=len(pts)
    m=a+b+c
    assert r==(n+m-3)//(m-2)
    rows=[]
    for i in range(a):
        for j in range(b):
            for k in range(c):
                source=0
                for t,(x,y,z) in enumerate(pts):
                    X,Y,Z=(x>>i)&1,(y>>j)&1,(z>>k)&1
                    source |= (Y*Z)<<(t*m+i)
                    source |= (X*Z)<<(t*m+a+j)
                    source |= (X*Y)<<(t*m+a+b+k)
                rows.append(source)
    # Gaussian elimination on columns with their provenance bit-vectors.
    basis={}
    for l in range(r*m):
        v=sum(((row>>l)&1)<<i for i,row in enumerate(rows))
        w=1<<l
        while v:
            p=v.bit_length()-1
            if p not in basis:
                basis[p]=v,w
                break
            col,weights=basis[p]
            v^=col
            w^=weights
    assert len(basis)==n
    right=[0]*(r*m)
    for k in range(n):
        v=1<<k
        w=0
        while v:
            col,weights=basis[v.bit_length()-1]
            v^=col
            w^=weights
        for l in range(r*m):
            if (w>>l)&1:right[l]|=1<<k
    for j,row in enumerate(rows):
        assembled=0
        for l,x in enumerate(right):
            if (row>>l)&1:assembled^=x
        assert assembled==1<<j
    X,Y,Z=[sum(p[q]<<(t*s) for t,p in enumerate(pts)) for q,s in enumerate((a,b,c))]
    U,V,W=[sum(right[t*m+h+i]<<((t*s+i)*n) for t in range(r) for i in range(s))
             for h,s in ((0,a),(a,b),(a+b,c))]
    return (X,Y,Z,U,V,W)


def main():
    count=0
    for (a,b,c),pts in POINTS.items():
        src=Path(__file__).with_name(f'GF2Data{a}_{b}_{c}.lean').read_text()
        recorded=tuple(int(v,16) for v in re.findall(r'0x[0-9a-f]+',src))
        assert inverse(a,b,c,pts)==recorded
        print('PASS',a,b,c,'r',len(pts),'rows',a*b*c)
        count+=1
    print('PASS',count,'packed right inverses, all rows and all columns verified.')


if __name__=='__main__':main()

