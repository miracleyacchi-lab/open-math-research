"""Independent bounded exact controls for the sibling nu3 proof audit.

The symbolic receiver kernels are recovered by nullspace, rather than by
copying the closed-form columns from the sibling verifier. Nothing in the
nu3 directory is written.
"""
from pathlib import Path
import hashlib
import json
import sympy as S

HERE = Path(__file__).resolve().parent
NU3 = HERE.parent/'nu3'


def radial_checks():
    T, t = S.symbols('T t')
    counts = dict(reserved_annihilations=0, new_tail_coefficients=0,
                  safe_scalar_columns=0, isolated_special_columns=0)
    for s in range(4, 13):
        def divided(r):
            return sum(t**(r-1-j)*T**j for j in range(r))
        def ell(poly):
            poly = S.Poly(S.expand(poly), T)
            assert poly.degree() <= 2*s-1
            total = 0
            for (j,), c in poly.terms():
                value = 1 if j == 0 else -t if j == 1 else 0 if j <= s else (-1)**(j-s-1)*t**j
                total += c*value
            return S.expand(total)
        assert ell(T+t) == 0
        for r in range(3, s+2):
            assert ell(divided(r)) == 0
            counts['reserved_annihilations'] += 1
        for r in range(s+1, 2*s):
            assert ell((T+t)*divided(r)) == 0
            counts['reserved_annihilations'] += 1
        for poly, expected in [
            (divided(1), 1), (divided(s+2), t**(s+1)),
            ((T+t)*divided(3), -t**3),
            ((T+t)*divided(2), -t**2)]:
            assert S.expand(ell(poly)-expected) == 0
            counts['new_tail_coefficients'] += 1
        for b in range(s-1):
            for ell_power in range(4, s+2):
                if b+ell_power <= s:
                    coefficient = (ell_power+(b%2))//2-1
                    expected = coefficient*t**(s+b+ell_power-1)
                    assert ell(divided(s+1+b)*divided(ell_power)) == expected
                    counts['safe_scalar_columns'] += 1
        for ell_power in range(3, s):
            for source_power in (2, 3):
                expected = -t**(ell_power+source_power-2)
                assert ell(divided(source_power)*divided(ell_power)) == expected
                counts['isolated_special_columns'] += 1
    return counts


def receiver_checks():
    z, q = S.symbols('z q')
    X = S.zeros(4, 9)
    for row in range(4):
        for col in range(2*row, 2*row+3):
            X[row, col] = 1
    D = S.diag(*[S.Integer(2)**i for i in range(1, 10)])
    vp = X.col_join(X*D).nullspace()
    wp = X.col_join(X*D**2).nullspace()
    assert len(vp) == len(wp) == 1
    v, w = vp[0]/vp[0][0], wp[0]/wp[0][0]
    CL = S.Matrix.hstack(v, S.diag(*[z**i for i in range(1,10)])*v, D**3*w, D**2*w)
    identities = [
        ((1,2,3,4), -84*z*(z-1)*(7*z**2-68*z+80)),
        ((1,5,6,7), 56*z*(z-1)*(1425*z**5-8898*z**4+14336*(z**3+z**2+z+1))),
        ((3,4,5,6), -1344*z**3*(z-1)*(7*z**2-68*z+80)),
        ((2,4,6,8), -292950*z**2*(z-1)*(z+1)*(z**2-32)*(z**2-8)),
        ((3,4,5,9), 224*z**3*(z-1)*(7*z**5+7*z**4+7*z**3+7*z**2-15756*z+30000)),
    ]
    for rows, expected in identities:
        actual = CL[[i-1 for i in rows], :].det()
        assert S.expand(actual-expected) == 0
    qD = S.diag(*[q**i for i in range(1,10)])
    for j in range(4):
        assert S.expand((X*qD*v)[j]-q*(q-1)*(q-2)/2*(q*q/2)**j) == 0
        assert S.expand((X*qD*w)[j]-q*(q-1)*(q-4)/4*(q*q/4)**j) == 0
    supports = [((1,2),(1,-1)), ((6,7,8),(-1,1,-1)),
                ((8,9),(-1,1)), ((1,3,5,7,9),(1,-1,1,-1,1))]
    for positions, values in supports:
        alpha = S.zeros(9,1)
        for pos, value in zip(positions, values):
            alpha[pos-1] = value
        assert X*alpha == S.zeros(4,1)
    return dict(symbolic_support_minors=5,
                symbolic_vandermonde_column_identities=8,
                directly_checked_support_vectors=4,
                kernels_recovered_by='exact rational nullspaces, normalized at first coordinate')


def assembly_checks():
    count = 0
    for a in range(9, 502, 2):
        for gamma in range(1, (5*a-20)//9+1):
            if (a-gamma)%4:
                continue
            blocks = (a-gamma)//4
            if gamma <= blocks:
                values = [1]*gamma+[0]*(blocks-gamma)
            else:
                odd = blocks if (gamma-blocks)%2 == 0 else blocks-1
                values = [1]*odd+[0]*(blocks-odd)
                remaining = (gamma-odd)//2
                for i in range(odd):
                    used = min(2, remaining)
                    values[i] += 2*used
                    remaining -= used
                assert remaining == 0
            assert len(values) == blocks and set(values) <= {0,1,3,5}
            assert sum(values) == gamma
            sizes = [value+4 for value in values]
            assert sum(sizes) == a
            marks = sum((3*size+value)//4 for size,value in zip(sizes,values))
            assert marks == (3*a+gamma)//4
            reserve = sum({0:2,1:3,3:4,5:5}[value] for value in values)
            assert reserve >= gamma
            count += 1
    return dict(exact_assembly_pairs=count, a_range='odd 9 through 501')


def main():
    result = dict(status='PASS', radial=radial_checks(), receiver=receiver_checks(),
                  assembly=assembly_checks(),
                  scope='Independent bounded checks accompany a proof audit; no universal high-projection conclusion.')
    names = ['NONZERO_TAIL_PAIRED_REDUCTION.md','GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md',
             'verify_geometric_receivers.py','GEOMETRIC_PAIRED_CHECKS.json']
    result['reviewed_sha256'] = {name:hashlib.sha256((NU3/name).read_bytes()).hexdigest() for name in names}
    (HERE/'NU3_REVIEW_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
