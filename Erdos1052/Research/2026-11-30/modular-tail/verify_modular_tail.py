"""Independent exact rational check of the tail and all residual upper bounds.
Does not replay the entire search tree, hence not an independent proof of its coverage.
"""
import json,sys
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from sympy import primerange,factorint,isprime
from modular_tail_bound import P0

def main(path):
    j=json.load(open(path));N=j['N'];a=j['tail'];U,V,Q=a['U'],a['V'],a['Q'];qs=list(primerange(2,Q+1));sur=[]
    # Independent factorization criterion for exponents and modular powers.
    for u,v in product(range(1,U+1),range(V+1)):
        if (u+v)%2!=1 or 2**u*5**v<=N+1:continue
        if (v==0 and u>1 and not isprime(u)) or (v>0 and gcd(u,v)>1):continue
        if any(pow(2,u,q)*pow(5,v,q)%q==1 for q in qs):continue
        sur.append((u,v))
    assert set(sur)==set(map(tuple,a['survivors']))
    T=F(2*(N+2),N)*(sum((F(1,2**u*5**v) for u,v in sur),F(0))+F(5,4*2**U)+F(1,4*5**V))
    assert T==F(a['tail_exact'])
    P=j['candidates'];factor={p:factorint(p+1) for p in set(P)|P0};assert all(isprime(p) for p in factor)
    fs={p:F(p+1,p) for p in factor};children={};leaves=[]
    for p in P:
        ch=set(factor[p])-{2,5}
        if ch:children.setdefault(min(ch),[]).append(p)
        else:leaves.append(p)
    own0={3}|{q for p in P0 for q in factor[p] if q not in (2,5)}
    L={int(q):p for q,p in j['unknown_parent_minima'].items()};t={q:F(p+1,p-1) for q,p in L.items()}
    small=list(primerange(2,98));tested=0
    for q,p in L.items():
        start=max(1,(N+2+2*q-1)//(2*q));k=(p+1)//(2*q);assert p==2*q*k-1
        def permitted(k):
            x=2*q*k-1;return k%3==1 and k%q!=0 and all(x%r!=0 for r in small) and all((x+1)%r!=0 for r in own0)
        assert permitted(k) and not any(permitted(r) for r in range(start,k));tested+=1
    checked=0;min_a=10**9;max_err=F(0)
    for s,a,u,am,em,cnt in j['residuals']:
        sel,alive=int(s,16),int(a,16);core=P0|{p for i,p in enumerate(P) if sel>>i&1};A={p for i,p in enumerate(P) if alive>>i&1};owned={3}
        for p in core:
            for q,k in factor[p].items():
                if q in (2,5):continue
                assert q in core and k==1 and q not in owned;owned.add(q)
        va=sum(factor[p].get(2,0) for p in core);ve=max(41,1+sum(factor[p].get(5,0) for p in core));assert am==va+(2-va)%4 and em==ve+int(ve%2==0) and cnt==len(core)
        frontier=core-owned;dp={}
        for q in sorted(A|frontier,reverse=True):
            dp[q]=max([t[q]]+[fs[p]*dp[p] for p in children.get(q,[]) if p in A])
        exact=prod(fs[p] for p in core)*prod(dp[q] for q in frontier)*prod(fs[p]*dp[p] for p in leaves if p in A)/(1-T)*(1+F(1,2**am))*(1+F(1,5**em))
        bound=F(u,j['scale']);assert exact<=bound;max_err=max(max_err,bound-exact);min_a=min(min_a,am);checked+=1
    print(json.dumps({'tail_equal':True,'tail_survivors':len(sur),'minimum_parent_checks':tested,'exact_residual_checks':checked,'minimum_a':min_a,'max_fixed_point_overestimate_approx':float(max_err),'independent_full_tree_replay':False},indent=2))
if __name__=='__main__':main(sys.argv[1])
