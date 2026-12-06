"""Exact modular tests of actual common-factor residual star stacks."""
import ast
from pathlib import Path
import numpy as np
from residual import build
from verify import rank
from star_search import data,whole_capacity_possible,menus

def examples():
    return [ast.literal_eval(s.removeprefix('FOUND ')) for s in Path(__file__).with_name('search.log').read_text().splitlines() if s.startswith('FOUND ')]

def test(rec,p):
    a,b,c,r,m,T,sol,x,H=rec
    q,s,pj,x0,H0=data(a,c,m,T)
    assert (x,H)==(x0,H0) and min(H)>=0 and all(pj[j]<=s[j] for j in range(b))
    assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
    assert not whole_capacity_possible(a,c,m,T)
    menu=menus(a,c,m,T);assert set(sol)==set(menu)
    assert all(v in menu[g] for g,v in sol.items())
    receivers=[j for R,l in sol.values() for j in R];assert len(set(receivers))==len(receivers)
    for attempt in range(4):
        B,h,w,C=build(a,b,c,m,T,p,attempt)
        assert C==0 and h==H and w==[m[g]*x[g] for g in range(b)]
        ranks={g:rank(np.vstack([B[j,g] for j in R]),p) for g,(R,l) in sol.items()}
        if any(ranks[g]!=w[g] for g in sol):
            print('RETRY',a,b,c,p,attempt,ranks,flush=True);continue
        break
    else: raise AssertionError('star stack rank')
    # Zero limit uses the star edges; nonzero weights correspond to actual
    # inverse rescaling of the vector-collision factor coordinates.
    selected={(j,g) for g,(R,l) in sol.items() for j in R}
    vals=[]
    for eps in (0,1,2):
        A=np.vstack([np.hstack([B[j,g]*(1 if (j,g) in selected else eps)%p if (j,g) in B else np.zeros((h[j],w[g]),dtype=np.int64) for g in range(b)]) for j in range(b)])
        vals.append(rank(A,p))
    assert vals[0]==sum(w) and max(vals[1:])==sum(w)
    print(f'{a}x{b}x{c} r={r} p={p} H={sum(h)} W={sum(w)} split={[(g,R,w[g],[h[j] for j in R],ranks[g]) for g,(R,l) in sol.items() if len(R)>1]} rank_eps={vals} attempt={attempt}',flush=True)

if __name__=='__main__':
    for rec in examples():
        for p in (1009,1013):test(rec,p)
