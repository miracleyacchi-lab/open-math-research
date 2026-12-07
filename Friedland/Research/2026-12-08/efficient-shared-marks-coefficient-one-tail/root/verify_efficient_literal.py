#!/usr/bin/env python3
"""Exact controls for the overlapping-mark detector and its full-surplus nu3 lift.

The construction below is new. The independently pinned radial/mixed-equation
engine reconstructs the ORIGINAL equations, including both core-tail terms.
No predicted Schur matrix is passed to that engine. Finite controls support,
and do not replace, the arbitrary-dimensional proof.
"""
from pathlib import Path
from itertools import combinations
import importlib.util
import json
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'sources' / 'PREVIOUS_LITERAL_EQUATIONS.py'
spec = importlib.util.spec_from_file_location('pinned_literal_equations', SOURCE)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
P = old.PRIME
CACHE = {}
META = {}


def rank(x):
    return len(old.rref(x, x.shape[1], P)[1])


def kernel(x):
    m, n = x.shape
    if m == 0:
        return np.eye(n, dtype=np.int64)
    rr, piv = old.rref(x, n, P)
    free = [j for j in range(n) if j not in piv]
    z = np.zeros((n, len(free)), dtype=np.int64)
    for j, col in enumerate(free):
        z[col, j] = 1
    z[piv, :] = -rr[:len(piv), free] % P
    assert not np.any(x @ z % P)
    return z


def counts(n, d):
    assert (n+d) % 4 == 0 and 5*d <= 3*n
    if 3*d <= n:
        return 0, d, (n-3*d)//4
    return (3*d-n)//4, (3*n-5*d)//4, 0


def new_factors(nu, a, gamma, prime=P):
    assert prime == P
    key = (nu, a, gamma)
    if key in CACHE:
        return CACHE[key]
    rng = np.random.default_rng(2026120800+nu*100000+a*100+gamma)
    s = (a-1)//2
    h = s + (nu == 3)
    n, d = (a, gamma) if nu == 1 else (a-5, gamma-1)
    c5, c3, c4 = counts(n, d)
    ordinary_nodes, rows = [], []
    offset = 0
    group = 0
    for size in [5]*c5+[3]*c3+[4]*c4:
        scale = pow(17, group+1, P)
        ordinary_nodes.extend((scale*j) % P for j in range(1,size+1))
        patterns = [[1,1,1,0,0],[0,0,1,1,1]] if size == 5 else [[1]*size]
        for pattern in patterns:
            row = np.zeros(n, dtype=np.int64)
            row[offset:offset+size] = pattern
            rows.append(row)
        offset += size
        group += 1
    assert offset == n
    X0 = np.array(rows, dtype=np.int64).reshape((-1,n))
    K0 = kernel(X0)
    t0 = np.array(ordinary_nodes, dtype=np.int64)
    assert rank(X0) == len(rows)
    for j in [1,2]:
        assert rank(np.concatenate([X0,X0*np.array([pow(int(t),j,P) for t in t0]) % P])) == 2*len(rows)
    while True:
        W = K0 @ rng.integers(0,P,size=(K0.shape[1],d),dtype=np.int64) % P
        if rank(W) == d:
            break
    xm, ym, zm = [], [], []
    lift_ranks = []
    if nu == 3:
        special_X = [[0,0,1,2,3],[-1,2,0,0,1],[1,-1,0,1,1],[-1,2,2,1,4]]
        special_Y = [[0,1],[1,2],[0,1],[1,-1]]
        special_Z = [[1,0],[0,1],[1,2],[0,1]]
        for x,y,z in zip(special_X,special_Y,special_Z):
            xx=np.zeros(a,dtype=np.int64); yy=np.zeros(h,dtype=np.int64);zz=yy.copy()
            xx[:5]=x;yy[s-1:]=y;zz[s-1:]=z
            xm.append(xx);ym.append(yy);zm.append(zz)
        nodes = list(range(1,6))+ordinary_nodes
        component = np.zeros((a,gamma),dtype=np.int64)
        component[:5,0]=[1,1,1,1,-1]
        component[5:,1:]=W
        first_offset=5
    else:
        nodes=ordinary_nodes
        component=W
        first_offset=0
    for row in X0:
        xx=np.zeros(a,dtype=np.int64); yy=np.zeros(h,dtype=np.int64)
        xx[first_offset:]=row;yy[s-1]=1
        xm.append(xx);ym.append(yy);zm.append(yy.copy())
    if nu == 3:
        U=kernel(W.T)
        for attempt in range(20):
            E=rng.integers(0,P,size=(n//2,U.shape[1]),dtype=np.int64) @ U.T % P
            lift_ranks=[rank(np.concatenate([E,E*t0 % P])),
                        rank(np.concatenate([E,E*(t0*t0 % P) % P]))]
            if lift_ranks == [n,n]:
                break
        else:
            raise AssertionError(('E witness not found',key,lift_ranks))
        for row in E:
            xx=np.zeros(a,dtype=np.int64); yy=np.zeros(h,dtype=np.int64)
            xx[5:]=row;yy[s]=1
            xm.append(xx);ym.append(yy);zm.append(yy.copy())
    while True:
        change=rng.integers(0,P,size=(gamma,gamma),dtype=np.int64)
        if rank(change)==gamma:
            break
    alpha=component @ change % P
    xm=np.array(xm,dtype=np.int64).T % P
    ym=np.array(ym,dtype=np.int64) % P
    zm=np.array(zm,dtype=np.int64) % P
    assert rank(alpha)==gamma and not np.any(xm.T @ alpha % P)
    assert xm.shape[1] == (nu*a+gamma)//4
    assert len(set(nodes))==a and len(set(t*t % P for t in nodes))==a
    assert not np.any(ym[:,:gamma]) and not np.any(zm[:,:gamma])
    META[str(key)]=dict(nu=nu,a=a,gamma=gamma,ordinary_slices=n,
                      ordinary_surplus=d,five_slice_two_mark_groups=c5,
                      three_slice_scalar_groups=c3,four_slice_padding_groups=c4,
                      E_lift_ranks=lift_ranks,first_annihilator_dimension=K0.shape[1],
                      mixed_first_rank=rank(xm),first_reserve_rank=rank(alpha),
                      global_common_mixed_factors=True,nodes=nodes)
    CACHE[key]=(nodes,xm,ym,zm,alpha)
    return CACHE[key]


def exact_gadget():
    D=sp.diag(1,2,3,4,5)
    X=sp.Matrix([[1,1,1,0,0],[0,0,1,1,1]])
    A=sp.Matrix([[-1,1,1],[1,0,0],[0,-1,-1],[0,1,0],[0,0,1]])
    H=sp.Matrix.vstack(X*D**3,X*D**4,X,X*D**2)
    L=sp.Matrix.hstack(*H.T.nullspace()).T
    V=L*sp.Matrix.vstack(sp.zeros(4,5),X,X*D**2)
    assert X*A==sp.zeros(2,3) and H.rank()==5 and L*H==sp.zeros(3,5)
    coefficients={}
    for I in combinations(range(5),3):
        base=int(sp.prod(i+1 for i in I))
        c=sp.factor(10625*V[:,I].det()*A[I,:].det())
        coefficients[base]=coefficients.get(base,0)+c
    coefficients={b:c for b,c in coefficients.items() if c}
    expected={8:-7584,10:sp.Rational(100875,8),12:63099,15:-131625,
              20:55125,24:-278640,30:sp.Rational(5032125,8),40:-342000}
    assert coefficients==expected
    assert V[:,[0,1]].rank()==2
    assert V[:,[0,2,3]].det()==-sp.Rational(63099,10625)
    small=[(V*D**n*A).det() for n in [1,2]]
    assert small==[-sp.Rational(3092313,21250),-sp.Rational(27857277,2125)]
    dominance40=342000*40**3-sp.Rational(5032125,8)*30**3
    dominance24=278640-55125-63099-sp.Rational(100875,8)
    assert dominance40>0 and dominance24>0
    return dict(H_rank=5,L=L.tolist(),V=V.tolist(),kernel_basis=A.tolist(),
                determinant_coefficients={str(b):str(c) for b,c in coefficients.items()},
                n1_det=str(small[0]),n2_det=str(small[1]),
                dominance40_at_n3=str(dominance40),dominance24_coefficients=str(dominance24),
                three_node_response_minor='-63099/10625',
                all_n_proved_symbolically=True)


def main():
    old.factors=new_factors
    results=[]
    cases=[(1,29,11),(3,31,11),(1,59,21),(3,61,21)]
    for nu,a,g in cases:
        ideals=[([(i,0,0) for i in range(g)],'first_axis'),
                ([(0,j,0) for j in range(g)],'second_axis'),
                ([(0,0,l) for l in range(g)],'third_axis')]
        mixed=[(0,0,l) for l in range(g-4)]+[(0,1,0),(0,1,1),(1,0,0),(1,0,1)]
        ideals.append((mixed,'two_first_levels_and_unequal_long_rows'))
        for I,label in ideals:
            assert old.is_ideal(I) and len(I)==g
            result=old.literal_case(nu,a,g,I,label)
            result.pop('special_scale',None)
            result['first_factor_rank']=META[str((nu,a,g))]['mixed_first_rank']
            results.append(result)
            print('LITERAL_PASS',nu,a,g,label,flush=True)
    out=dict(status='PASS',prime=P,finite_controls_only=True,formal_lean_checked=False,
             original_equations_source=str(SOURCE.name),exact_gadget=exact_gadget(),
             configurations=META,cases=results,
             scope='All-dimension claims are proved by polynomial determinants, incidence, Borel, and exact core arithmetic; these are independent literal-equation controls.')
    (HERE/'EFFICIENT_LITERAL_CHECKS.json').write_text(json.dumps(out,indent=2,default=str)+'\n')
    print('ALL_PASS',len(results),'literal systems',flush=True)


if __name__=='__main__':
    main()
