"""Integer checks of the even-run language bound; independent of gap.cpp."""
from itertools import product
from pathlib import Path
import json

def fib(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a

def legal(w):
    return all(len(run)%2==0 for run in w.split('0')[1:-1])

def chi(x):return 1 if x%5 in (1,4) else -1

def bad(x):return x%2==0 and (x-chi(x))%3!=0

def main():
    words=0
    for k in range(19):
        allowed=0
        for i in range(1<<k):
            w=format(i,f'0{k}b') if k else ''
            allowed+=legal(w);words+=1
        assert allowed==fib(k+3)-1
    transitions=0; windows=0; max_g={}
    # Exhaustively inspect every residue for smaller moduli. Two independent
    # routes: direct bad predicate and normalized mod-3 affine evolution.
    for T in range(2,9):
        D=5**T; P=4*D//5;x=1;first_bad=None;last_bad=None;g=0;last_zero=None
        # Start at bad x=6, giving a cyclic boundary without ambiguity.
        x=6
        for i in range(P):
            y=(2*x)%D;b=int(2*x>=D)
            assert y%2==b and chi(y)==-chi(x)
            assert (y*chi(y)-x*chi(x)-D*b*chi(x))%3==0
            transitions+=1
            if bad(x):
                if first_bad is None:first_bad=i
                if last_bad is not None:g=max(g,i-last_bad)
                last_bad=i
            if b==0:
                good=not bad(y)
                if last_zero is not None:
                    j,g0=last_zero
                    if good and g0:assert (i-j-1)%2==0;windows+=1
                last_zero=(i,good)
            x=y
        assert x==6 and first_bad==0 and last_bad is not None
        max_g[T]=max(g,P-last_bad)
    rows=[list(map(int,l.split())) for l in Path('gaps.tsv').read_text().splitlines()]
    for T,D,g,x,*_ in rows:
        k=D.bit_length(); assert g<=k+fib(k+3)
        if T in max_g:assert max_g[T]==g
        y=x
        for _ in range(g-1):assert not bad(y);y=2*y%D
        assert bad(y)
    print(json.dumps(dict(status='EVEN_RUN_LANGUAGE_REGRESSIONS_ACCEPTED',words=words,transitions=transitions,good_zero_pairs=windows,full_small_periods=max_g,universal_bound_checks=len(rows)),sort_keys=True,indent=2))
if __name__=='__main__':main()
