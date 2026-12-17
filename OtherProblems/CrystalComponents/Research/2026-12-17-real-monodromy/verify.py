#!/usr/bin/env python3
"""Exact finite diagnostics; requires SymPy. Not a uniqueness proof."""
from itertools import combinations
from math import gcd
import sympy as s


def main():
    x,z=s.symbols('x z')
    a,b=s.Integer(0),s.Integer(1)
    critical={}
    for i in range(2,18):
        a,b=b,s.expand((x-2)*b-a+1)
        f=s.Poly(x*b*(2*b-1),x,domain=s.ZZ)
        df=f.diff()
        assert f.degree()==2*i-1 and f.count_roots(0,4)==f.degree()
        assert s.gcd(f,df).degree()==0
        assert df.count_roots(0,4)==df.degree()==2*i-2
        R=s.Poly(s.resultant(f.as_expr()-z,df.as_expr(),x),z).primitive()[1]
        assert R.degree()==2*i-2 and s.gcd(R,R.diff()).degree()==0
        critical[i]=R
    pairs=0
    for i,j in combinations(critical,2):
        assert s.gcd(critical[i],critical[j]).degree()==0,(i,j)
        N,M=2*i-1,2*j-1
        genus=((N-1)*(M-1)-(gcd(N,M)-1))//2
        assert genus>=2
        pairs+=1
    print('sympy='+s.__version__)
    print(f'polynomial_cases={len(critical)}\ncritical_resultant_pairs={pairs}\nshared_critical_value_pairs=0\nPASS')

if __name__=='__main__':
    main()
