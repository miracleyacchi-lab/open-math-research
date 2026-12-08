"""Exact symbolic certificates and literal controls for the paired receivers.

No finite test is promoted to an all-dimension claim.  The proof is in the
two Markdown notes.  All files read/written by this script are in this new
round4/nu3 directory, apart from standard Python libraries.
"""
from pathlib import Path
import hashlib
import json
import sys
sys.dont_write_bytecode = True
import sympy as S
import numpy as np
from experiment_pair_gadget import P, literal, rank, kernel

HERE = Path(__file__).resolve().parent
z = S.symbols('z')


def chain(u, L=None):
    b = 2*u+1
    X = S.zeros(u, b)
    for j in range(u):
        for i in (2*j, 2*j+1, 2*j+2):
            X[j, i] = 1
    t = [S.Integer(2)**(i+1) for i in range(b)]
    D = S.diag(*t)
    v = S.Matrix([S.Rational(1, 2**(i//2)) if i%2 == 0
                  else -S.Rational(3, 2**(i//2+1)) for i in range(b)])
    w = S.Matrix([S.Rational(1, 2**(2*(i//2))) if i%2 == 0
                  else -S.Rational(5, 2**(2*(i//2)+2)) for i in range(b)])
    second = S.Matrix([v[i]*z**(i+1) for i in range(b)]) if L is None else D**L*v
    C = S.Matrix.hstack(v, second, D**3*w, D**2*w)
    return X, D, v, w, C


def symbolic_checks():
    X, D, v, w, C = chain(4)
    assert X*v == S.zeros(4, 1) and X*D*v == S.zeros(4, 1)
    assert X*w == S.zeros(4, 1) and X*D**2*w == S.zeros(4, 1)
    expected = {
        'first_four': ((1,2,3,4), -84*z*(z-1)*(7*z**2-68*z+80)),
        'middle_four': ((3,4,5,6), -1344*z**3*(z-1)*(7*z**2-68*z+80)),
        'seven_triple_complement': ((1,5,6,7), 56*z*(z-1)*(1425*z**5-8898*z**4+14336*z**3+14336*z**2+14336*z+14336)),
        'nine_odd_support_complement': ((2,4,6,8), -292950*z**2*(z-1)*(z+1)*(z**2-32)*(z**2-8)),
        'nine_three_plus_two_complement': ((3,4,5,9), 224*z**3*(z-1)*(7*z**5+7*z**4+7*z**3+7*z**2-15756*z+30000)),
    }
    records = []
    for name, (rows, formula) in expected.items():
        determinant = S.factor(C[[i-1 for i in rows], :].det())
        assert S.expand(determinant-formula) == 0
        records.append({'name': name, 'one_based_rows': rows,
                        'determinant': str(determinant)})
    # The inequalities in the proof use only these exact positive quantities.
    assert (7*z**2-68*z+80).subs(z,16) == 784
    assert 1425*16-8898 > 0
    assert 7*16**4-15756 > 0
    # The column formula is a symbolic identity in q=2^e; the power q^(2j)
    # is kept symbolic, so this checks every integer exponent simultaneously.
    q = S.symbols('q', nonzero=True)
    for u in (2,3,4):
        X, D, v, w, C = chain(u)
        qD = S.diag(*[q**(i+1) for i in range(2*u+1)])
        f1, f2 = (q-1)*(q-2)/2, (q-1)*(q-4)/4
        for j in range(u):
            assert S.simplify((X*qD*v)[j]-q*f1*(q*q/2)**j) == 0
            assert S.simplify((X*qD*w)[j]-q*f2*(q*q/4)**j) == 0
        assert X.col_join(X*D).rank() == 2*u
        assert X.col_join(X*D**2).rank() == 2*u
    return records


def vector(b, support, values):
    out = S.zeros(b, 1)
    for i, value in zip(support, values):
        out[i-1] = value
    return out


def local_control(u, L, pattern):
    X, D, v, w, C = chain(u, L)
    b, d = 2*u+1, 2*u-3
    Wbasis = X.nullspace()
    assert C.rank() == 4
    alphas = {}
    if u == 4 and pattern == [3,2]:
        alphas[0] = vector(b, [6,7,8], [-1,1,-1])
        alphas[1] = vector(b, [1,2], [1,-1])
    elif u == 4 and pattern[:2] == [2,2]:
        alphas[0] = vector(b, [1,2], [1,-1])
        alphas[1] = vector(b, [8,9], [-1,1])
    elif u == 4 and pattern[0] >= 2:
        alphas[0] = vector(b, [1,3,5,7,9], [1,-1,1,-1,1])
    elif u == 3 and pattern[0] == 3:
        alphas[0] = vector(b, [2,3,4], [-1,1,-1])
    elif u == 3 and pattern[0] == 2:
        alphas[0] = vector(b, [1,2], [1,-1])
    cols, exponents = [], []
    for group, size in enumerate(pattern):
        ns = [L+2+j for j in range(size)]
        if group not in alphas:
            assert size == 1
            for candidate in Wbasis:
                candidate_col = D**ns[0]*candidate
                if S.Matrix.hstack(C, *cols, candidate_col).rank() == 5+len(cols):
                    alphas[group] = candidate
                    break
            assert group in alphas
        alpha = alphas[group]
        assert X*alpha == S.zeros(u, 1)
        for n in ns:
            cols.append(D**n*alpha)
            exponents.append(n)
    aug_rank = S.Matrix.hstack(C, *cols).rank()
    assert aug_rank == 4+sum(pattern)
    return {'u': u, 'slices': b, 'L': L, 'pattern': pattern,
            'exponents': exponents, 'homogeneous_quotient_generators': 4,
            'augmented_rank': aug_rank, 'independent_residual_columns': sum(pattern)}


def literal_controls():
    # Full actual a9: the five columns all use the same reserved long cell.
    a, s, h = 9, 4, 5
    X0 = np.zeros((4,a), dtype=np.int64)
    for j in range(4):
        X0[j, 2*j:2*j+3] = 1
    X = np.repeat(X0, 2, axis=0)
    ym = np.zeros((8,h), dtype=np.int64)
    ym[0::2,s-1], ym[1::2,s] = 1,1
    zm = ym.copy()
    A = kernel(X0)
    Aexact = S.Matrix.hstack(*S.Matrix(X0.tolist()).nullspace())
    Aexact_mod = np.asarray([[int(v)%P for v in row] for row in Aexact.tolist()], dtype=np.int64)
    assert np.array_equal(A, Aexact_mod)
    forcing = [(A[:,j], 0, 1) for j in range(5)]
    nodes = np.array([pow(2,i+1,P) for i in range(a)], dtype=np.int64)
    assert not np.any(X@A % P)
    H, B, metadata = literal(a,X,ym,zm,True,forcing,nodes)
    H0, _, _ = literal(a,X,ym,zm,False,forcing,nodes)
    assert rank(H) == 27 and rank(np.column_stack((H,B))) == 32
    assert rank(H0) == 25
    records = [{'case': 'actual_a9_geometric_common_first_axis', 'a': a,
                'homogeneous_rank': rank(H), 'augmented_rank': rank(np.column_stack((H,B))),
                'zero_tail_homogeneous_rank': rank(H0), 'gamma': 5, **metadata}]
    factors = {'prime': P, 'a': a, 'nodes': nodes.tolist(), 'X0': X0.tolist(),
               'X': X.tolist(), 'ym': ym.tolist(), 'zm': zm.tolist(), 'alpha_mod_prime': A.tolist(),
               'alpha_exact_integer': [[int(v) for v in row] for row in Aexact.tolist()],
               'forcing_cells': [[j,0,1] for j in range(5)]}
    (HERE/'GEOMETRIC_A9_ACTUAL_FACTORS.json').write_text(json.dumps(factors,indent=2)+'\n')
    # Full actual a13, containing one five-slice paired block and two perfect
    # four-slice blocks: check each isolated source with its real correction.
    a, s, h = 13, 6, 7
    xrows, tags = [], []
    for j in range(2):
        row=np.zeros(a,dtype=np.int64); row[2*j:2*j+3]=1
        xrows.extend([row.copy(),row.copy()]); tags.extend([0,1])
    for offset in (5,9):
        row=np.zeros(a,dtype=np.int64); row[offset:offset+4]=1
        xrows.append(row); tags.append(0)
        for shift in (0,2):
            row=np.zeros(a,dtype=np.int64); row[offset+shift:offset+shift+2]=1
            xrows.append(row); tags.append(1)
    X=np.asarray(xrows,dtype=np.int64)
    ym=np.zeros((10,h),dtype=np.int64)
    for j,tag in enumerate(tags): ym[j,s-1+tag]=1
    zm=ym.copy()
    alpha=np.zeros(a,dtype=np.int64);alpha[0],alpha[1]=1,P-1
    assert not np.any(X@alpha % P)
    nodes=np.array([pow(2,i+1,P) for i in range(a)],dtype=np.int64)
    for name,b in [('reserved',0),('star_source',s-1),('E_source',s)]:
        H,B,metadata=literal(a,X,ym,zm,True,[(alpha,b,1)],nodes)
        hom,aug=rank(H),rank(np.column_stack((H,B)))
        assert hom==39 and aug==40,(name,hom,aug)
        assert (metadata['nonzero_core_tail_corrections']>0)==(name!='reserved')
        records.append({'case':'actual_a13_'+name,'a':a,'homogeneous_rank':hom,
                        'augmented_rank':aug,'gamma':1,**metadata})
    return records


def main():
    identities=symbolic_checks()
    patterns={2:[[1]],3:[[3],[2,1],[1,1,1]],
              4:[[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]]}
    local=[local_control(u,L,pattern) for L in (4,7) for u in (2,3,4)
           for pattern in patterns[u]]
    actual=literal_controls()
    docs=['NONZERO_TAIL_PAIRED_REDUCTION.md','GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md']
    report={'status':'PASS','symbolic_minor_identities':identities,
            'column_formula_identity':'checked as a rational polynomial in q=2^e for u=2,3,4',
            'local_exact_rational_controls':local,'literal_controls_prime':P,
            'literal_actual_controls':actual,
            'literal_lifting':'The simple chain alpha basis is computed over the rationals and reduced modulo the prime, with equality checked. The a13 first-pair alpha is the integer vector (1,-1,0,...,0). Every radial pivot is nonzero modulo the prime. Thus each nonzero modular minor witnesses the same rational actual system in characteristic zero.',
            'scope':'Uniform statements use the symbolic proofs; finite controls verify the actual equations and both core-tail corrections. No full high-projection or universal nu3 theorem is asserted.',
            'proof_sha256':{name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in docs}}
    (HERE/'GEOMETRIC_PAIRED_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':'PASS','symbolic_minors':len(identities),
                      'local_patterns_checked':len(local),'actual_systems':len(actual),
                      'actual_ranks':[(r['case'],r['homogeneous_rank'],r['augmented_rank']) for r in actual],
                      'proof_sha256':report['proof_sha256']},indent=2))


if __name__=='__main__': main()
