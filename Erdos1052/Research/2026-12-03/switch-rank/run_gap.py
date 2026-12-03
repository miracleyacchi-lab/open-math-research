#!/usr/bin/env python3
"""Finite exact gaps for bounded J = leaves + consecutive unary switches."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from functools import lru_cache
import json

@lru_cache(None)
def prime(p):return p>=2 and (p==2 or p%2 and all(p%d for d in range(3,isqrt(p)+1,2)))

class Resource(Exception):pass

def search(T,J,limit=2**22,maxnodes=100_000):
    todo=[(1,(),F(1),False,0,0)];nodes=edges=0;largest=1;maxhi=0;mingap=T-1
    try:
        while todo:
            p,roots,f,prev,L,S=todo.pop();nodes+=1;largest=max(largest,p);g=T-f;mingap=min(mingap,g)
            if nodes>maxnodes:raise Resource('NODE_LIMIT')
            hi=int(4*T*J/g)+1;maxhi=max(maxhi,hi)
            if hi>limit:raise Resource('LABEL_LIMIT')
            for k in range(len(roots)+1):
                for children in combinations(roots,k):
                    LL=L+(k==0);SS=S+(prev and k==1 and children[0]!=p)
                    if LL+SS>J:continue
                    d=prod(children);u=2
                    while u*d<=hi+1:
                        v=u
                        while v*d<=hi+1:
                            q=v*d-1
                            if q>p and q!=5 and prime(q):
                                ff=f*F(q+1,q)
                                if ff<T:
                                    RR=tuple(sorted((set(roots)-set(children))|{q}));todo.append((q,RR,ff,k==1,LL,SS));edges+=1
                            v*=5
                        u*=2
        return {'T':str(T),'J':J,'status':'CLOSED','nodes':nodes,'edges':edges,'max_label':largest,'max_bound':maxhi,'delta':str(mingap/2)}
    except Resource as ex:
        return {'T':str(T),'J':J,'status':'OPEN','reason':str(ex),'nodes':nodes,'edges':edges,'max_label':largest,'max_bound':maxhi}

if __name__=='__main__':
    out=[]
    for J in range(0,7):
        out.append(search(F(2),J))
    for J in range(1,4):
        out.append(search(F(5,4),J))
    print(json.dumps(out,indent=2))
