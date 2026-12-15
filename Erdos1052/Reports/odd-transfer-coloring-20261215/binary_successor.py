#!/usr/bin/env python3
"""No upper bound on a is assumed. Exact first missing binary-prime bounds."""
from fractions import Fraction as F
from math import prod
import deficit_search as D

def bound(X,roots,H,W):
    """roots include the true root 3. H,W are over the complete prefix rows.
    Return None if prefix cannot have a genuine extension; else integer bound.
    """
    Y=(5**X).bit_length()-1
    if W>X:return None
    A=prod(roots)
    d=5**(X-W)*A-2**(Y+H)
    if d<=0:return None
    # 3 cannot acquire a parent, so exclude it from the path count.
    r=len(roots)-1
    C=2*r+4*(X-W+1)
    P=1+F(2*C*5**(X-W)*A,2*d-1)
    return int(P)

def example(X):
    for five,_ in D.cases(X):
        rs=(3,)+tuple(r for r in D.K.FREE if r not in five)
        ps=D.K.labels(rs)
        H,W=D.K.dyadic(ps),D.K.charge(ps)
        P=bound(X,rs,H,W)
        out=[]
        # Candidate smallest missing ordinary prime; no assumption that
        # the compulsory prefix contains all labels below its largest.
        active=tuple(p for p in rs if p!=3)
        if P is not None:
            for mask in range(1<<len(active)):
                J=prod(p for i,p in enumerate(active) if mask>>i&1)
                h=1
                while 2**h*J-1<=P:
                    for w in range(X-W+1):
                        p=2**h*5**w*J-1
                        if p>P:break
                        if (h+w)%2 and D.possible_prime(p):
                            out.append(p)
                    h+=1
        print('X',X,'five',five,'binary roots',rs,'H',H,'W',W,
              'next prime upper',P,'candidate count',len(set(out)),
              'smallest candidates',sorted(set(out))[:12])
if __name__=='__main__':
    for X in (33,34):example(X)
