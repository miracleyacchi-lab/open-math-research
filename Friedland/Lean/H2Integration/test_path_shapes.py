"""Regression for the two index permutations in §§4.1 and 4.2.
The proof works over the complex numbers. Tests enumerate only the path
dimensions, the anti-diagonal indices, and the selected endpoint budgets.
"""
from itertools import product
from unittest import TestCase, main

def inspect(h,k,n,w,e,t,low):
    wide=[(0,i) for i in range(h+k)]+[(1,i) for i in range(e)]+[(2,i) for i in range(h)]
    thin=[(0,i) for i in range(n)]+[(1,i) for i in range(w)]
    wl={v:(t+1-v[0] if low else t+v[0]) for v in wide}
    sl={v:(t+v[0] if low else t+1-v[0]) for v in thin}
    L,S=(sl,wl) if low else (wl,sl)
    actual_in={(a,b,d) for a,b in product(L,S) for d in range(L[a],S[b])}
    actual_out={(a,b,d) for a,b in product(L,S) for d in range(S[b],L[a])}
    def cell(a,b,d):
        return (b,a,d) if low else (a,b,d)
    g=[cell((0,j),(0,i),t) for i,j in product(range(n),range(h+k))]
    short=[cell((2,j),(1,r%w),t-int(low)+r//w) for r,j in product(range(2*w),range(h))]
    long=[cell((2,j),(0,i),t+1-2*int(low)) for i,j in product(range(n),range(h))]
    middle=[cell((1,0),(1,i),t) for i in range(e*w)]
    reads=short+long+middle
    G,D=sum(L.values()),sum(S.values())
    A,B=G+len(L),D+len(S)
    return g,reads,actual_in,actual_out,(A,G,B,D),sum(x==t for x in L.values())

class PathShapes(TestCase):
    def test_index_ranges(self):
        for h,k,n,w,e,t,low in product(range(2,6),range(1,4),[4,9,14],[1,2,3],range(2),[3,4,5,11],range(2)):
            if 11*k>=3*(2*h+e) or 11*w>=3*n:continue
            g,rows,iv,ov,(A,G,B,D),chosen=inspect(h,k,n,w,e,t,low)
            self.assertEqual(len(g),len(iv))
            self.assertEqual(len(rows),len(ov))
            self.assertEqual(set(g),iv)
            self.assertEqual(set(rows),ov)
            self.assertEqual((len(g),len(rows)),((h+k)*n,h*n+2*h*w+e*w))
            self.assertEqual(A*D-G*B,len(g)-len(rows))
            self.assertEqual(chosen,n if low else h+k)
            self.assertLessEqual(chosen,A-G)
            self.assertLessEqual(A+chosen,2*G)
            if 5*A+2*G-(4*B+D)>=A-G:
                self.assertLessEqual(chosen+4*B+D,5*A+2*G)
if __name__=='__main__':
    main()
