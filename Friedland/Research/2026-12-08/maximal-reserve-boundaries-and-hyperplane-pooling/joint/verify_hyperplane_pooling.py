"""Exact checks of the actual-factor hyperplane pooling proof; no floating ranks.

Run: OPENBLAS_NUM_THREADS=1 python -u verify_hyperplane_pooling.py
The literal derivative implementation is separate from the normal-column code.
"""
from __future__ import annotations
import json
from pathlib import Path
import numpy as np

OUT = Path(__file__).resolve().parent

def rref(a, p):
    a = np.asarray(a, dtype=np.int64).copy() % p
    n, m = a.shape
    pivots = []
    row = 0
    for col in range(m):
        nz = np.flatnonzero(a[row:, col])
        if not len(nz):
            continue
        j = row + int(nz[0])
        a[[row, j]] = a[[j, row]]
        a[row] = (a[row] * pow(int(a[row, col]), -1, p)) % p
        ids = np.flatnonzero(a[:, col])
        ids = ids[ids != row]
        a[ids] = (a[ids] - a[ids, col, None] * a[row]) % p
        pivots.append(col)
        row += 1
        if row == n:
            break
    return a[:row], pivots

def nullspace(a, p):
    rr, piv = rref(a, p)
    free = [j for j in range(a.shape[1]) if j not in piv]
    ans = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    for h, j in enumerate(free):
        ans[j, h] = 1
        ans[piv, h] = -rr[:, j] % p
    return ans

class Echelon:
    def __init__(self, width, p):
        self.width, self.p = width, p
        self.rows = {}

    def add(self, block):
        for v in np.asarray(block, dtype=np.int64):
            v = v.copy() % self.p
            for j in sorted(self.rows):
                if v[j]:
                    v = (v - v[j] * self.rows[j]) % self.p
            nz = np.flatnonzero(v)
            if len(nz):
                j = int(nz[0])
                self.rows[j] = v * pow(int(v[j]), -1, self.p) % self.p
        return len(self.rows)

def evaluate(forms, y, d, b, p):
    # forms columns are vectorized actual A-by-B bilinear forms.
    return np.einsum('abh,b->ah', forms.reshape(d, b, -1), y) % p

def make_system(d, b, u, p, seed):
    t = (d - 1) * (b - 2) + 1
    c = t + u
    n = 2*d + b - 3
    k, q = divmod(n, d)
    rng = np.random.default_rng(seed)
    x = rng.integers(1, p, (t, d), dtype=np.int64)
    y = rng.integers(1, p, (t, b), dtype=np.int64)
    ys = rng.integers(1, p, b, dtype=np.int64)
    radial = np.stack([np.outer(xi, yi).ravel() % p for xi, yi in zip(x, y)])
    L = nullspace(radial, p)
    if L.shape[1] != n:
        raise ArithmeticError('radial rank')
    eb, ea = np.eye(b, dtype=np.int64), np.eye(d, dtype=np.int64)
    norms = []
    for i in range(t):
        extra = np.stack([np.outer(x[i], v).ravel() for v in eb] +
                         [np.outer(v, y[i]).ravel() for v in ea])
        Ni = nullspace(np.vstack([radial, extra]), p)
        ev = evaluate(Ni, ys, d, b, p)
        if Ni.shape[1] != d-1 or len(rref(ev, p)[1]) != d-1:
            raise ArithmeticError('normal or common evaluation rank')
        if np.any((x[i] @ ev) % p):
            raise AssertionError('actual evaluation is not in x_i perp')
        norms.append(Ni)
    probes = []
    for j in range(u):
        Y = rng.integers(1, p, (k, b), dtype=np.int64)
        if len(rref(Y, p)[1]) != k:
            raise ArithmeticError('free plane rank')
        for row in Y:
            z = np.zeros(c, dtype=np.int64)
            z[t+j] = 1
            probes.append((row, z))
    residual = t*(d-1) + u*q
    J = (residual+d-1)//d
    # A single full-spark Vandermonde coefficient choice for every final prefix.
    nodes = rng.choice(np.arange(1, p, dtype=np.int64), c, replace=False)
    z = np.ones(c, dtype=np.int64)
    for _ in range(J):
        probes.append((ys.copy(), z.copy()))
        z = z * nodes % p
    blocks = norms + [L]*u
    D0 = t*(d-1)+n*u
    echelon = Echelon(D0, p)
    ranks = [0]
    for yy, zz in probes:
        block = np.concatenate([evaluate(F, yy, d, b, p)*zz[j] % p
                                for j, F in enumerate(blocks)], axis=1)
        rank = echelon.add(block)
        ranks.append(rank)
        if rank != min(d*(len(ranks)-1), D0):
            raise ArithmeticError(f'prefix rank {len(ranks)-1}: {rank}')
    return {'d':d,'b':b,'c':c,'t':t,'u':u,'n':n,'k':k,'q':q,
            'p':p,'seed':seed,'initial_conormal':D0,
            'prefix_ranks':ranks}, (x, y, probes)

def literal_check(d, b, c, x, y, probes, p):
    # Generate literal tensor derivative directions, with explicit 3 indices.
    # This does not use any computed normal-space basis or projection.
    N = d*b*c
    ec = np.eye(c, dtype=np.int64)
    ea = np.eye(d, dtype=np.int64)
    eb = np.eye(b, dtype=np.int64)
    ech = Echelon(N, p)
    for i, (xx, yy) in enumerate(zip(x, y)):
        zz = ec[i]
        for aa in ea:
            ech.add([np.einsum('a,b,c->abc',aa,yy,zz).ravel()])
        for bb in eb:
            ech.add([np.einsum('a,b,c->abc',xx,bb,zz).ravel()])
        for cc in ec:
            ech.add([np.einsum('a,b,c->abc',xx,yy,cc).ravel()])
    t = len(x)
    n = d*b-t
    D0 = t*(d-1)+n*(c-t)
    initial = len(ech.rows)
    assert initial == N-D0, (initial, N-D0)
    ranks = [initial]
    for E, (yy, zz) in enumerate(probes, 1):
        for aa in ea:
            ech.add([np.einsum('a,b,c->abc',aa,yy,zz).ravel()])
        ranks.append(len(ech.rows))
        assert ranks[-1] == min(N, N-D0+d*E), (E,ranks[-1],N-D0+d*E)
    return {'ambient':N, 'initial_rank':initial, 'prefix_ranks':ranks}

def main():
    configurations = [
        (2,3,0),(3,3,0),(3,4,0),(3,5,0),(4,3,0),(4,4,0),
        (4,5,0),(5,4,0),(5,5,0),(5,6,0),(7,5,0),(7,8,0),
        (3,3,2),(3,4,2),(3,5,3),(4,3,2),(4,5,2),(4,6,2),
        (5,3,2),(5,6,2),(5,7,3),(7,8,1),(7,9,1),
    ]
    literal_set = {(3,4,0),(4,4,0),(5,4,0),(3,4,2),(5,6,2)}
    evidence = {'status':'PASS','fields':[1009,1013], 'systems':[],
                'finite_field_retries':[], 'family_arithmetic':[]}
    for p in evidence['fields']:
        for idx, (d,b,u) in enumerate(configurations):
            n=2*d+b-3
            k,q=divmod(n,d)
            assert u == 0 or q == 0 or (k>=d-q and b-k>=max(2,q))
            for attempt in range(20):
                seed=2026120800 + p*100 + idx*20 + attempt
                try:
                    result, factors = make_system(d,b,u,p,seed)
                    break
                except ArithmeticError as exc:
                    evidence['finite_field_retries'].append(
                        {'d':d,'b':b,'u':u,'p':p,'seed':seed,'reason':str(exc)})
            else:
                raise RuntimeError('20 failed specializations')
            if (d,b,u) in literal_set:
                result['literal'] = literal_check(d,b,result['c'],*factors,p)
            evidence['systems'].append(result)
            print(json.dumps({k:result[k] for k in ('d','b','c','t','u','p','seed')}
                             | {'prefixes':len(result['prefix_ranks']),
                                'literal':'literal' in result}), flush=True)
    for d in range(5,1004,2):
        b=d+1;t=d*d-2*d+2;g=(3*d-1)//2;a=g*d;u=(d-1)*t//2;c=t+u;r=g*t
        assert b<=a<=c<=(a-1)*(b-1)
        assert a*b*c==r*(a+b+c-2)
        assert t*(d-1)+(3*d-2)*u==d*(g-1)*t
        evidence['family_arithmetic'].append({'d':d,'format':[b,a,c],'r':r})
    evidence['summary']={
        'systems':len(evidence['systems']),
        'reduced_prefix_ranks':sum(len(x['prefix_ranks']) for x in evidence['systems']),
        'literal_systems':sum('literal' in x for x in evidence['systems']),
        'literal_prefix_ranks':sum(len(x['literal']['prefix_ranks']) for x in evidence['systems'] if 'literal' in x),
        'finite_field_retries':len(evidence['finite_field_retries']),
        'family_arithmetic_controls':len(evidence['family_arithmetic'])}
    (OUT/'HYPERPLANE_POOLING_CHECKS.json').write_text(json.dumps(evidence,indent=2)+'\n')
    print(json.dumps(evidence['summary'])+' PASS', flush=True)

if __name__ == '__main__':
    main()
