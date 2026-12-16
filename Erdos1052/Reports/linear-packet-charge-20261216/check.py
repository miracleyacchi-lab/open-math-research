from fractions import Fraction as Q
from itertools import combinations
from math import prod, gcd

def search(r, relax=True):
    target=Q(16,15); eps=Q(4,5**r); low=target-eps; high=target+eps
    count=0; maxbound=0; survivors=[]
    def dfs(last, roots, budget, F, seq):
        nonlocal count,maxbound
        count+=1
        assert F.denominator%3 and F.denominator%5
        if F>high:return
        if F>=low:
            survivors.append((seq,budget,F));return
        if not budget:return
        B=int(2*budget/(low-F));maxbound=max(B,maxbound)
        for size in range(len(roots)+1):
            for children in combinations(roots,size):
                c=prod(children)
                for h in range(1,budget+1):
                    u=(2**h)*c; w=0
                    while u<=B+1:
                        p=u-1
                        if p>last and p>=7 and p%3==1 and p%5 and all(gcd(p,z)==1 for z in seq):
                            # Deliberately permit composite labels; actual prime forests included.
                            newF=F*Q(p+1,p)
                            dfs(p,tuple(z for z in roots if z not in children)+(p,),budget-h,newF,seq+(p,))
                        u*=5;w+=1
    dfs(1,(),5,Q(1),())
    print('r',r,'states',count,'maxbound',maxbound,'survivors',len(survivors))
    if survivors: print('first',survivors[:5])
    return survivors
if __name__=='__main__':
    for r in (7,13,19,31,43): search(r)
    def F(*a): return prod(Q(p+1,p) for p in a)
    for a in [(7,),(19,19,19)]: assert F(*a)*Q(5,4)<Q(8,5)
    for a in [(3,7),(7,7,7)]: assert F(*a)*Q(25,24)<Q(8,5)
    for a in [(7,13,37),(7,19,23),(19,23,29,31,37)]: assert F(*a)*Q(125,124)<Q(32,25)
    for a in [(19,31,31,31),(31,31,31,31,31)]: assert F(*a)*Q(25,24)<Q(32,25)
    print('9 exact numerical inequalities passed')
