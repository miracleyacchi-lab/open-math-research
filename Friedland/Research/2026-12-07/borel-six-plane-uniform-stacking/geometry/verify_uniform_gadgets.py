#!/usr/bin/env python3
"""Independent integer acceptance of padded actual Schur gadgets.

Imports neither producer nor SymPy/NumPy. Rebuilds actual homogeneous and
inhomogeneous rows, accepts integer left kernels, recomputes every
Cauchy--Binet coefficient, and proves all exponents by an exact tail bound.
"""
from pathlib import Path
from itertools import combinations,permutations
import hashlib,json

HERE=Path(__file__).resolve().parent

def product(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def determinant3(M):
    out=0
    for pi in permutations(range(3)):
        inv=sum(pi[i]>pi[j] for i in range(3) for j in range(i+1,3))
        out+=(-1 if inv%2 else 1)*M[0][pi[0]]*M[1][pi[1]]*M[2][pi[2]]
    return out

def rank(M,p):
    A=[[v%p for v in row] for row in M];rr=0
    for c in range(len(A[0])-1,-1,-1):
        choices=[j for j in range(rr,len(A)) if A[j][c]]
        if not choices:continue
        j=choices[-1];A[j],A[rr]=A[rr],A[j]
        z=pow(A[rr][c],-1,p);A[rr]=[v*z%p for v in A[rr]]
        for j in range(rr+1,len(A)):
            z=A[j][c]
            if z:A[j]=[(v-z*w)%p for v,w in zip(A[j],A[rr])]
        rr+=1
        if rr==len(A):break
    return rr

def reconstructed(C):
    a,k,nu=C['a0'],C['k0'],C['nu'];X=C['X'];t=C['nodes']
    Y=C.get('Y',[[1,0] for _ in range(k)])
    Z=C.get('Z',[[1,0] for _ in range(k)])
    H=[];Q=[]
    for mark in range(k):
        yz,ye=Y[mark];zz,ze=Z[mark]
        for arm in range(4):
            # Unknown star variable is divided by t_i^3 to clear denominators.
            v=[X[i][mark]*[zz*t[i]**3,zz*t[i]**4,yz,yz*t[i]**2][arm] for i in range(a)]
            if nu==3:
                v += [X[i][mark]*ze*([1,t[i]][arm] if arm<2 else 0) for i in range(a)]
                v += [X[i][mark]*ye*([1,t[i]**2][arm-2] if arm>=2 else 0) for i in range(a)]
            H.append(v)
            Q.append([X[i][mark]*yz*([1,t[i]**2][arm-2] if arm>=2 else 0) for i in range(a)])
    return H,Q

def accept(path):
    C=json.loads(path.read_text());a,k,nu=C['a0'],C['k0'],C['nu']
    assert (a,k,nu,C['start_exponent']) in ((13,4,1,6),(15,12,3,7))
    H,Q=reconstructed(C)
    assert H==C['H'] and Q==C['Q']
    assert len(H)==a*nu+3 and len(H[0])==a*nu
    L=C['L'];B=product(L,Q)
    assert len(L)==3 and all(v==0 for row in product(L,H) for v in row)
    assert B==C['B']
    ranks={}
    for p in (1009,1013):
        ranks[p]=dict(H=rank(H,p),L=rank(L,p),X=rank(C['X'],p),A=rank(C['A'],p))
        assert ranks[p]==dict(H=a*nu,L=3,X=k,A=3)
    assert all(v==0 for row in product(list(map(list,zip(*C['X']))),C['A']) for v in row)
    t=C['nodes'];A=C['A'];families={}
    sources=dict(AA=A,BB=[[r[0],t[i]*r[0],t[i]**2*r[0]] for i,r in enumerate(A)],
                 AB=[[r[0],r[1],t[i]*r[0]] for i,r in enumerate(A)],
                 AC=[[r[0],r[1],t[i]**2*r[0]] for i,r in enumerate(A)])
    for name,M in sources.items():
        F=C['families'][name];assert M==F['matrix']
        co={}
        for ids in combinations(range(a),3):
            b=determinant3([[r[i] for i in ids] for r in B])
            d=determinant3([M[i] for i in ids])
            base=t[ids[0]]*t[ids[1]]*t[ids[2]]
            co[base]=co.get(base,0)+b*d
        co={p:c for p,c in co.items() if c}
        assert co=={int(p):c for p,c in F['coefficients'].items()}
        E=F['exponent_certificate'];s0=C['start_exponent'];cut=E['cutoff']
        top=max(co);lead=co[top]
        dominant=abs(lead)*top**cut
        remainder=sum(abs(c)*base**cut for base,c in co.items() if base!=top)
        assert dominant>remainder>=0
        assert [top,lead,dominant,remainder,dominant-remainder]==[E[key] for key in ('top_base','leading_coefficient','dominant_at_cutoff','remainder_at_cutoff','margin')]
        vals=[]
        for s in range(s0,cut):
            value=sum(c*base**s for base,c in co.items())
            assert value!=0;vals.append([s,value])
        assert vals==E['finite_values']
        direct=[]
        for s in sorted(set([s0,cut,cut+1])):
            D=product([[v*t[i]**s for i,v in enumerate(row)] for row in B],M)
            d=determinant3(D)
            assert d==sum(c*base**s for base,c in co.items()) and d!=0
            direct.append(dict(exponent=s,determinant=d))
        families[name]=dict(terms=len(co),start=s0,dominance_from=cut,top_base=top,
                            leading_coefficient=lead,margin=dominant-remainder,
                            intermediate_nonzero_values=len(vals),direct_matrix_checks=direct)
    result=dict(file=path.name,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                kind=C['kind'],a0=a,k0=k,nu=nu,exact_integer_annihilation=True,ranks=ranks,
                families=families,
                infinite_proof='For s>=cut, each (base/top)^s decreases; the strict dominant-term inequality persists. Earlier exponents are checked by exact integers.')
    print('INDEPENDENT_UNIFORM_GADGET_PASS',C['kind'],'ranks',ranks,'cutoffs',{n:f['dominance_from'] for n,f in families.items()},flush=True)
    return result

if __name__=='__main__':
    results=[accept(HERE/(kind+'_uniform_gadget.json')) for kind in ('nu1','nu3')]
    (HERE/'independent_uniform_gadget_results.json').write_text(json.dumps(results,indent=2)+'\n')
    print('ALL_UNIFORM_GADGETS_ACCEPTED',len(results),'all_integer_exponents_from',6,7,flush=True)
