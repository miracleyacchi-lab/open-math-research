#!/usr/bin/env python3
"""Independent literal-equation controls for compressed mixed-profile Borel detectors.

The proof is symbolic for arbitrary dimensions. These finite exact field
computations check its connection to the original radial and mixed-head
equations, including nontrivial coordinate permutations and mixed ideals.
No saved Schur matrix, Schur kernel, or detector producer is imported.
"""
from pathlib import Path
import json
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
PRIME = 1000003


def rref(matrix, coefficient_columns, prime=PRIME):
    out = np.array(matrix, dtype=np.int64) % prime
    pivots = []
    for col in range(coefficient_columns):
        pos = len(pivots)
        candidates = np.flatnonzero(out[pos:, col])
        if not len(candidates):
            continue
        selected = pos + int(candidates[0])
        out[[pos, selected]] = out[[selected, pos]]
        out[pos] = out[pos] * pow(int(out[pos, col]), -1, prime) % prime
        affected = np.flatnonzero(out[:, col])
        affected = affected[affected != pos]
        out[affected] = (out[affected] - out[affected, col:col+1] * out[pos]) % prime
        pivots.append(col)
        if len(pivots) == out.shape[0]:
            break
    return out, pivots


def is_ideal(ideal):
    cells = set(ideal)
    return all((i, j, k) in cells for a, b, c in cells
               for i in range(a+1) for j in range(b+1) for k in range(c+1))


def adaptive_powers(s, gamma, ideal):
    assert len(ideal) == gamma and is_ideal(ideal)
    projection = sorted({(b, c) for _, b, c in ideal})
    rows = [1 + max(c for b, c in projection if b == j)
            for j in range(1 + max(b for b, _ in projection))]
    offsets = [sum(rows[:j]) for j in range(len(rows))]
    yc, zc = [None]*(s-1), [None]*(s-1)
    for j, e in enumerate(offsets):
        yc[j] = s+1+e
    for c in range(1 + max(c for _, c in projection)):
        zc[c] = 4+c
    for assigned, available in [(yc, range(s+1, 2*s)), (zc, range(3, s+2))]:
        remaining = iter(x for x in available if x not in assigned)
        for i, value in enumerate(assigned):
            if value is None:
                assigned[i] = next(remaining)
        assert len(set(assigned)) == s-1
    displacements = [offsets[b]+c for b, c in projection]
    assert sorted(displacements) == list(range(len(projection)))
    weights = [gamma*i + offsets[b]+c for i, b, c in ideal]
    assert len(set(weights)) == gamma
    assert max(offsets[b]+c for _, b, c in ideal) <= gamma-1
    assert all(yc[b] + zc[c] - 2 <= 2*s-1 for _, b, c in ideal)
    return yc, zc, rows, offsets, weights


def inherited_nu1_factors(nu, a, gamma, prime=PRIME):
    s, h = (a-1)//2, (a-1)//2 + (nu == 3)
    base = 5 if nu == 3 else 3
    padding = (a-base*gamma)//4
    assert padding >= 0 and base*gamma+4*padding == a
    k = (nu*a+gamma)//4
    assert 4*k == nu*a+gamma
    nodes, xcols, yrows, zrows = [], [], [], []
    alpha = np.zeros((a, gamma), dtype=np.int64)
    X = [[0,0,1,2,3],[-1,2,0,0,1],[1,-1,0,1,1],[-1,2,2,1,4]]
    Y = [[0,1],[1,2],[0,1],[1,-1]]
    Z = [[1,0],[0,1],[1,2],[0,1]]
    for group in range(gamma):
        scale = 6**group
        offset = base*group
        nodes.extend(scale*j for j in range(1, base+1))
        original_alpha = [1,1,1,1,-1] if nu == 3 else [1,-1,0]
        for j in range(gamma):
            alpha[offset:offset+base, j] = [v*pow(scale, gamma*j, prime) % prime
                                           for v in original_alpha]
        for label in range(4 if nu == 3 else 1):
            x = np.zeros(a, dtype=np.int64)
            x[offset:offset+base] = X[label] if nu == 3 else [1,1,1]
            y, z = np.zeros(h, dtype=np.int64), np.zeros(h, dtype=np.int64)
            if nu == 3:
                y[s-1:], z[s-1:] = Y[label], Z[label]
            else:
                y[s-1] = z[s-1] = 1
            xcols.append(x)
            yrows.append(y)
            zrows.append(z)
    next_node = max(nodes)+1
    for pad in range(padding):
        offset = base*gamma+4*pad
        nodes.extend(range(next_node, next_node+4))
        next_node += 4
        for label in range(3 if nu == 3 else 1):
            x = np.zeros(a, dtype=np.int64)
            y, z = np.zeros(h, dtype=np.int64), np.zeros(h, dtype=np.int64)
            if label == 0:
                x[offset:offset+4] = 1
                y[s-1] = z[s-1] = 1
            else:
                start = offset+2*(label-1)
                x[start:start+2] = 1
                y[s] = z[s] = 1
            xcols.append(x)
            yrows.append(y)
            zrows.append(z)
    xm = np.array(xcols, dtype=np.int64).T % prime
    ym, zm = np.array(yrows) % prime, np.array(zrows) % prime
    assert xm.shape == (a, k)
    assert len(set(t % prime for t in nodes)) == a
    assert len(set(t*t % prime for t in nodes)) == a
    assert np.all(xm.T @ alpha % prime == 0)
    assert not np.any(ym[:, :gamma]) and not np.any(zm[:, :gamma])
    return nodes, xm, ym, zm, alpha


def factors(nu, a, gamma, prime=PRIME):
    if nu == 1:
        return inherited_nu1_factors(nu,a,gamma,prime)
    assert nu == 3 and gamma % 2 == 1
    s, h = (a-1)//2, (a+1)//2
    base = 3*gamma+2
    padding = (a-base)//4
    assert padding >= 0 and base+4*padding == a
    k = (3*a+gamma)//4
    assert 4*k == 3*a+gamma
    # One five-slice gadget, followed by gamma-1 ordinary star triples.
    special_scale = 6**gamma+13
    nodes = [special_scale*j for j in range(1,6)]
    for group in range(gamma-1):
        nodes.extend(6**group*j for j in range(1,4))
    xcols, yrows, zrows = [], [], []
    components = np.zeros((a,gamma),dtype=np.int64)
    components[:5,gamma-1] = [1,1,1,1,-1]
    for group in range(gamma-1):
        components[5+3*group:8+3*group,group] = [1,-1,0]
    scales = [6**g for g in range(gamma-1)] + [special_scale]
    alpha = np.zeros((a,gamma),dtype=np.int64)
    for i in range(gamma):
        for group,scale in enumerate(scales):
            alpha[:,i] = (alpha[:,i]+components[:,group]*pow(scale,gamma*i,prime))%prime
    def add_mark(entries,y,z):
        x=np.zeros(a,dtype=np.int64)
        for index,value in entries:
            x[index]=value
        yy,zz=np.zeros(h,dtype=np.int64),np.zeros(h,dtype=np.int64)
        yy[s-1:],zz[s-1:]=y,z
        xcols.append(x); yrows.append(yy); zrows.append(zz)
    X=[[0,0,1,2,3],[-1,2,0,0,1],[1,-1,0,1,1],[-1,2,2,1,4]]
    Y=[[0,1],[1,2],[0,1],[1,-1]]
    Z=[[1,0],[0,1],[1,2],[0,1]]
    for x,y,z in zip(X,Y,Z):
        add_mark(list(enumerate(x)),y,z)
    for group in range(gamma-1):
        off=5+3*group
        add_mark([(off+j,1) for j in range(3)],[1,0],[1,0])
        add_mark([(off,1),(off+1,1)],[0,1],[0,1])
    for group in range(0,gamma-1,2):
        add_mark([(7+3*group,1),(7+3*(group+1),1)],[0,1],[0,1])
    next_node=max(nodes)+1
    for pad in range(padding):
        off=base+4*pad
        nodes.extend(range(next_node,next_node+4))
        next_node+=4
        add_mark([(off+j,1) for j in range(4)],[1,0],[1,0])
        add_mark([(off,1),(off+1,1)],[0,1],[0,1])
        add_mark([(off+2,1),(off+3,1)],[0,1],[0,1])
    xm=np.array(xcols,dtype=np.int64).T%prime
    ym,zm=np.array(yrows)%prime,np.array(zrows)%prime
    assert xm.shape==(a,k)
    assert len(nodes)==a
    assert len(set(t%prime for t in nodes))==a
    assert len(set(t*t%prime for t in nodes))==a
    assert len(set(pow(t,gamma,prime) for t in scales))==gamma
    assert np.all(xm.T@alpha%prime==0)
    assert not np.any(ym[:,:gamma]) and not np.any(zm[:,:gamma])
    return nodes,xm,ym,zm,alpha


def literal_case(nu, a, gamma, ideal, label):
    prime = PRIME
    s, h = (a-1)//2, (a-1)//2+(nu == 3)
    yc, zc, lengths, offsets, weights = adaptive_powers(s, gamma, ideal)
    nodes, xm, ym, zm, alpha = factors(nu, a, gamma)
    k = xm.shape[1]
    ytail = np.array([[pow(t, d, prime) for d in yc] + [pow(t, 3, prime)]
                     + ([0] if nu == 3 else []) for t in nodes], dtype=np.int64)
    ztail = np.array([[pow(t, d, prime) for d in zc] + [t % prime]
                     + ([0] if nu == 3 else []) for t in nodes], dtype=np.int64)
    reduced_h = np.zeros((4*k, nu*a), dtype=np.int64)
    reduced_b = np.zeros((4*k, gamma), dtype=np.int64)
    radial_rank_sum = 0
    for i in range(a):
        rows, rhs = [], []
        for j in range(a):
            if i == j:
                continue
            dy, dz = (ytail[j]-ytail[i]) % prime, (ztail[j]-ztail[i]) % prime
            dt, ds = (nodes[j]-nodes[i]) % prime, (nodes[j]**2-nodes[i]**2) % prime
            row = list(dt*dz % prime) + list(ds*dy % prime) + [dt*ds % prime]
            values = [int(alpha[i, u])*int(dy[b]) % prime * int(dz[c]) % prime
                      for u, b, c in ideal]
            rows.append(row)
            rhs.append(values)
        raw_radial = np.concatenate((np.array(rows), -np.array(rhs)), axis=1)
        rr, piv = rref(raw_radial, 2*h+1)
        assert len(piv) == a-1
        radial_rank_sum += len(piv)
        free = [col for col in range(2*h+1) if col not in piv]
        assert len(free) == nu
        kernel = np.zeros((2*h+1, nu), dtype=np.int64)
        particular = np.zeros((2*h+1, gamma), dtype=np.int64)
        for j, col in enumerate(free):
            kernel[col, j] = 1
        kernel[piv, :] = -rr[:, free] % prime
        particular[piv, :] = rr[:, 2*h+1:]
        mixed = np.zeros((4*k, 2*h+1), dtype=np.int64)
        corrections = np.zeros((4*k, gamma), dtype=np.int64)
        for mark in range(k):
            x = int(xm[i, mark])
            mixed[4*mark, :h] = x*zm[mark] % prime
            mixed[4*mark+1, :h] = (x*(nodes[i] % prime) % prime)*zm[mark] % prime
            mixed[4*mark+2, h:2*h] = x*ym[mark] % prime
            mixed[4*mark+3, h:2*h] = (x*pow(nodes[i], 2, prime) % prime)*ym[mark] % prime
            for col, (u, b, c) in enumerate(ideal):
                corrections[4*mark+1, col] = x*int(alpha[i,u]) % prime * int(ytail[i,b]) % prime * int(zm[mark,c]) % prime
                corrections[4*mark+3, col] = x*int(alpha[i,u]) % prime * int(ym[mark,b]) % prime * int(ztail[i,c]) % prime
        reduced_h[:, nu*i:nu*(i+1)] = mixed @ kernel % prime
        reduced_b = (reduced_b + mixed @ particular + corrections) % prime
    homogeneous_rr, piv = rref(np.concatenate((reduced_h, reduced_b), axis=1), nu*a)
    assert len(piv) == nu*a
    residual = homogeneous_rr[nu*a:, nu*a:]
    assert residual.shape == (gamma, gamma)
    _, aug_piv = rref(residual, gamma)
    assert len(aug_piv) == gamma, (nu, a, gamma, label)
    return dict(nu=nu,a=a,h=h,k=k,gamma=gamma,label=label,prime=prime,
                ideal=ideal,projection_row_lengths=lengths,y_offsets=offsets,
                separated_weights=weights,actual_y_power_order=yc,
                actual_z_power_order=zc,raw_radial_rank=radial_rank_sum,
                actual_homogeneous_rank=radial_rank_sum+nu*a,
                actual_augmented_rank=radial_rank_sum+nu*a+gamma,
                residual_matrix=residual.tolist(),core_tail_corrections_retained=True,special_scale=(6**gamma+13 if nu==3 else None),first_factor_rank=len(rref(xm,xm.shape[1])[1]))


def coefficient_controls():
    count = 0
    for s in range(4, 31):
        for b in range(s-3):
            for ell in range(4, s-b+1):
                p = s+1+b
                degree = p+ell-2
                counts = [sum(0 <= d-i < ell for i in range(p)) for d in range(degree+1)]
                actual = counts[0]-counts[1]+sum((-1)**(d-s-1)*counts[d] for d in range(s+1, degree+1))
                expected = (ell+(b % 2))//2-1
                assert actual == expected and expected > 0
                count += 1
    return count


def small_gadgets_exact():
    t = [sp.Integer(i) for i in [1,2,3]]
    H1 = sp.Matrix([[1]*3,t,[x**-3 for x in t],[x**-1 for x in t]])
    L1 = sp.Matrix([[-sp.Rational(60,11),1,-sp.Rational(36,11),sp.Rational(85,11)]])
    assert L1*H1 == sp.zeros(1,3) and H1.rank() == 3
    assert sp.expand(sp.prod([sp.Symbol('X')-i for i in [1,2,3]])*(sp.Symbol('X')+sp.Rational(6,11))) == sp.Symbol('X')**4-sp.Rational(60,11)*sp.Symbol('X')**3+sp.Rational(85,11)*sp.Symbol('X')**2-sp.Rational(36,11)
    X = sp.Matrix([[0,0,1,2,3],[-1,2,0,0,1],[1,-1,0,1,1],[-1,2,2,1,4]])
    Y, Z = sp.Matrix([[0,1],[1,2],[0,1],[1,-1]]), sp.Matrix([[1,0],[0,1],[1,2],[0,1]])
    L3 = sp.Matrix([[4133816,-3955704,-912705552,124611616,-250762473,96447105,72084996,-35326694,-57868263,19289421,285476768,-136623020,115736526,-38578842,-97804224,22467080]])
    rows = []
    for j in range(4):
        rows.extend([
            [X[j,i]*Z[j,0]*(i+1)**3 for i in range(5)]+[X[j,i]*Z[j,1] for i in range(5)]+[0]*5,
            [X[j,i]*Z[j,0]*(i+1)**4 for i in range(5)]+[X[j,i]*Z[j,1]*(i+1) for i in range(5)]+[0]*5,
            [X[j,i]*Y[j,0] for i in range(5)]+[0]*5+[X[j,i]*Y[j,1] for i in range(5)],
            [X[j,i]*Y[j,0]*(i+1)**2 for i in range(5)]+[0]*5+[X[j,i]*Y[j,1]*(i+1)**2 for i in range(5)]])
    H3 = sp.Matrix(rows)
    assert L3*H3 == sp.zeros(1,15)
    det = int(H3[1:,:].det())
    assert det == -42859404288
    alpha = [1,1,1,1,-1]
    detector = [-int(alpha[i]*sum(X[j,i]*Y[j,0]*(L3[4*j+2]+L3[4*j+3]*(i+1)**2) for j in range(4)))//2 for i in range(5)]
    assert detector == [-19289421,77157684,-104399496,-130834528,522204375]
    margin = detector[-1]*5**4-sum(abs(detector[i])*(i+1)**4 for i in range(4))
    assert margin == 283173923666
    return dict(nu1_rank=3,nu1_coefficients=['49/11','-304/11','0'],nu3_rank=15,
                nu3_deleted_row_zero_minor=det,nu3_normalized_coefficients=detector,
                nu3_uniform_positivity_margin_at_n4=margin)


def main():
    assert sp.isprime(PRIME)
    cases=[]
    six=[([(i,0,0) for i in range(3)],'AAA'),
         ([(0,i,0) for i in range(3)],'BBB'),
         ([(0,0,i) for i in range(3)],'CCC'),
         ([(0,0,0),(1,0,0),(0,1,0)],'AB'),
         ([(0,0,0),(1,0,0),(0,0,1)],'AC'),
         ([(0,0,0),(0,1,0),(0,0,1)],'BC')]
    five=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,0)]
    seven=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,0,1)]
    cube9=[(i,j,k) for i in range(2) for j in range(2) for k in range(2)]+[(2,0,0)]
    eleven=cube9+[(3,0,0),(2,1,0)]
    jobs=[(15,3,I,label) for I,label in six]
    jobs += [(21,5,five,'unequal_rows'),(27,7,seven,'mixed_faces'),
             (33,9,cube9,'cube_plus_axis'),(35,11,eleven,'base_mixed_11'),
             (39,11,eleven,'padded_mixed_11'),
             (35,11,[(i,0,0) for i in range(11)],'axis_A_11'),
             (35,11,[(0,i,0) for i in range(11)],'axis_B_11'),
             (35,11,[(0,0,i) for i in range(11)],'axis_C_11')]
    for a,g,I,label in jobs:
        cases.append(literal_case(3,a,g,I,label))
        print('LITERAL_PASS',a,g,label,flush=True)
    for nu,a,g,I,label in [(3,17,5,five,'relaxed_core_boundary_17'),
                            (1,21,7,seven,'relaxed_core_boundary_21'),
                            (3,23,7,seven,'relaxed_core_boundary_23'),
                            (3,29,9,cube9,'relaxed_core_boundary_29')]:
        cases.append(literal_case(nu,a,g,I,label))
        print('LITERAL_PASS',nu,a,g,label,flush=True)
    result=dict(status='PASS' ,finite_controls_only=True,formal_lean_checked=False,
                prime=PRIME,small_exact_gadgets=small_gadgets_exact(),cases=cases,
                scope='Independent original radial/mixed equations; all-dimension conclusion is proved separately by nonzero-polynomial and Borel arguments.')
    (HERE/'COMPRESSED_LITERAL_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
    print('ALL_PASS',len(cases),'compressed literal cases',flush=True)

if __name__=='__main__':
    main()
