#!/usr/bin/env python3
"""Exact padded Schur gadget; all exponent values follow by domination."""
from pathlib import Path
from itertools import combinations
from math import gcd,lcm
import json,random,time
import sympy as S

H=Path(__file__).resolve().parent

def primitive(vec):
    den=lcm(*[int(v.q) for v in vec]);out=[int(v*den) for v in vec]
    g=gcd(*out);out=[v//g for v in out]
    first=next(v for v in out if v)
    if first<0:out=[-v for v in out]
    return out

def det3(M):
    return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])

def coefficients(B,A,t):
    ans={}
    for ids in combinations(range(len(t)),3):
        dB=det3([[B[r][j] for j in ids] for r in range(3)])
        if not dB:continue
        dA=det3([A[j] for j in ids]);c=dB*dA
        if c:
            prod=t[ids[0]]*t[ids[1]]*t[ids[2]]
            ans[prod]=ans.get(prod,0)+c
    return {int(p):int(c) for p,c in sorted(ans.items()) if c}

def certify_exponents(coeffs,start):
    assert coeffs
    top=max(coeffs);lead=coeffs[top]
    for cutoff in range(start,2001):
        dominant=abs(lead)*pow(top,cutoff)
        remainder=sum(abs(c)*pow(p,cutoff) for p,c in coeffs.items() if p<top)
        if dominant>remainder:break
    else:raise AssertionError('domination not reached')
    tests=[]
    for n in range(start,cutoff):
        value=sum(c*pow(p,n) for p,c in coeffs.items())
        assert value!=0,('zero exponent',n)
        tests.append([n,value])
    return dict(start=start,cutoff=cutoff,top_base=top,leading_coefficient=lead,
                dominant_at_cutoff=dominant,remainder_at_cutoff=remainder,
                margin=dominant-remainder,finite_values=tests)

def make_nu1(trial):
    a,k,start=13,4,6;t=list(range(1,a+1));rng=random.Random(202612073000+trial)
    X=[[int(i==j) for j in range(k)] for i in range(k)]
    X += [[rng.randint(1,4) for _ in range(k)] for _ in range(a-k)]
    # Three prescribed independent final triples, with middle free coordinates zero.
    last=[[1,1,1],[1,2,3],[1,4,9]]
    A=[[0]*3 for _ in range(a)]
    for i in range(3):A[a-3+i]=last[i]
    for i in range(k):
        A[i]=[-sum(X[j][i]*A[j][c] for j in range(k,a)) for c in range(3)]
    assert S.Matrix(X).T*S.Matrix(A)==S.zeros(k,3)
    rows=[];Q=[]
    for l in range(k):
        for which in range(4):
            exp=[3,4,0,2][which]
            rows.append([X[i][l]*t[i]**exp for i in range(a)])
            Q.append([X[i][l]*(1 if which==2 else t[i]**2) if which>=2 else 0 for i in range(a)])
    M=S.Matrix(rows)
    L=S.Matrix([primitive(v) for v in M.T.nullspace()]);assert L.shape==(3,16)
    assert L*M==S.zeros(3,a)
    B=(L*S.Matrix(Q)).tolist();B=[[int(v) for v in r] for r in B]
    AA=A
    BB=[[A[i][0],t[i]*A[i][0],t[i]**2*A[i][0]] for i in range(a)]
    AB=[[A[i][0],A[i][1],t[i]*A[i][0]] for i in range(a)]
    AC=[[A[i][0],A[i][1],t[i]**2*A[i][0]] for i in range(a)]
    families={}
    for name,M0 in [('AA',AA),('BB',BB),('AB',AB),('AC',AC)]:
        co=coefficients(B,M0,t);cert=certify_exponents(co,start)
        families[name]=dict(matrix=M0,coefficients=co,exponent_certificate=cert)
    out=dict(kind='nu1',a0=a,k0=k,nu=1,gamma=3,nodes=t,X=X,A=A,H=rows,Q=Q,L=[[int(v) for v in rr] for rr in L.tolist()],B=B,
             trial=trial,random_seed=202612073000+trial,start_exponent=start,families=families)
    return out

def make_nu3(trial):
    a,k,start=15,12,7;t=list(range(1,a+1));rng=random.Random(202612073300+trial)
    U=S.Matrix([[rng.randint(-2,2) for j in range(k)] for i in range(k)])
    assert U.det()!=0
    V=S.Matrix([[rng.randint(-2,2) for j in range(3)] for i in range(k)])
    Xmat=U.col_join(V.T*U)
    X=[[int(v) for v in row] for row in Xmat.tolist()]
    change=S.Matrix([[1,1,1],[1,2,3],[1,4,9]])
    A0=(-V).col_join(S.eye(3));A=(A0*change).tolist()
    A=[[int(v) for v in row] for row in A]
    assert Xmat.T*S.Matrix(A)==S.zeros(k,3)
    Y=[[1,rng.randint(1,7)] for l in range(k)]
    Z=[[1,rng.randint(1,7)] for l in range(k)]
    rows=[];Q=[]
    for l in range(k):
        ys,ye=Y[l];zs,ze=Z[l]
        for which in range(4):
            rr=[0]*(3*a)
            for i in range(a):
                xi=X[i][l];ti=t[i]
                rr[i]=xi*[zs*ti**3,zs*ti**4,ys,ys*ti**2][which]
                rr[a+i]=xi*ze*(1 if which==0 else ti) if which<2 else 0
                rr[2*a+i]=xi*ye*(1 if which==2 else ti**2) if which>=2 else 0
            rows.append(rr)
            Q.append([X[i][l]*ys*(1 if which==2 else t[i]**2) if which>=2 else 0 for i in range(a)])
    M=S.Matrix(rows)
    L=S.Matrix([primitive(v) for v in M.T.nullspace()]);assert L.shape==(3,48),L.shape
    assert L*M==S.zeros(3,3*a)
    B=(L*S.Matrix(Q)).tolist();B=[[int(v) for v in r] for r in B]
    families={}
    for name,M0 in [('AA',A),('BB',[[A[i][0],t[i]*A[i][0],t[i]**2*A[i][0]] for i in range(a)]),
                    ('AB',[[A[i][0],A[i][1],t[i]*A[i][0]] for i in range(a)]),
                    ('AC',[[A[i][0],A[i][1],t[i]**2*A[i][0]] for i in range(a)])]:
        co=coefficients(B,M0,t);cert=certify_exponents(co,start)
        families[name]=dict(matrix=M0,coefficients=co,exponent_certificate=cert)
    return dict(kind='nu3',a0=a,k0=k,nu=3,gamma=3,nodes=t,X=X,A=A,Y=Y,Z=Z,H=rows,Q=Q,
                L=[[int(v) for v in rr] for rr in L.tolist()],B=B,
                trial=trial,random_seed=202612073300+trial,start_exponent=start,families=families)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--kind',choices=['nu1','nu3'],default='nu1');args=parser.parse_args()
    fn=make_nu1 if args.kind=='nu1' else make_nu3
    for trial in range(20):
        before=time.monotonic()
        try:out=fn(trial)
        except Exception as exc:
            print('RETRY',trial,str(exc),flush=True);continue
        (H/(args.kind+'_uniform_gadget.json')).write_text(json.dumps(out,indent=2)+'\n')
        print(args.kind.upper()+'_UNIFORM_GADGET_PASS',trial,'seconds',time.monotonic()-before,
              'cutoffs',{n:f['exponent_certificate']['cutoff'] for n,f in out['families'].items()},flush=True)
        break
    else:raise AssertionError('no gadget')
