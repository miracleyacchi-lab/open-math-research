"""Small exact controls to test the proposed intermediate interpolation statement.

These controls are not a proof of the uniform statement.
"""
import json
import numpy as np

MOD = 1009

def rank_mod(a):
    a = np.asarray(a, dtype=np.int64).copy() % MOD
    r = 0
    for j in range(a.shape[1]):
        inds = np.flatnonzero(a[r:, j])
        if not len(inds):
            continue
        p = r + int(inds[0])
        a[[p, r]] = a[[r, p]]
        a[r] = a[r] * pow(int(a[r, j]), -1, MOD) % MOD
        if r + 1 < len(a):
            a[r + 1:] = (a[r + 1:] - a[r + 1:, j, None] * a[r]) % MOD
        r += 1
        if r == min(a.shape):
            break
    return r

def partial_rows(b, c, t, e, seed):
    rng = np.random.default_rng(seed)
    rows = []
    for _ in range(t):
        x, y, z = [rng.integers(1, MOD, size=n, dtype=np.int64) for n in (3, b, c)]
        for i in range(3):
            row = np.zeros((3,b,c), dtype=np.int64)
            row[i,:,:] = np.outer(y,z) % MOD
            rows.append(row.ravel())
        for j in range(b):
            row = np.zeros((3,b,c), dtype=np.int64)
            row[:,j,:] = np.outer(x,z) % MOD
            rows.append(row.ravel())
        for k in range(c):
            row = np.zeros((3,b,c), dtype=np.int64)
            row[:,:,k] = np.outer(x,y) % MOD
            rows.append(row.ravel())
    for _ in range(e):
        y, z = [rng.integers(1, MOD, size=n, dtype=np.int64) for n in (b,c)]
        for i in range(3):
            row = np.zeros((3,b,c), dtype=np.int64)
            row[i,:,:] = np.outer(y,z) % MOD
            rows.append(row.ravel())
    return rows

if __name__ == '__main__':
    cases = [(3,4,4),(4,5,5),(4,6,6),(5,6,6),(5,7,7),(5,8,8),
             (6,7,7),(6,9,9),(6,10,10),(7,8,8),(7,10,10),(7,12,12)]
    result = []
    for b,c,t in cases:
        for cc in (c,c+2):
            d = 3*b*cc-t*(b+cc+1)
            e0 = (d+2)//3
            for e in sorted(set((0,max(0,e0-1),e0))):
                rank = rank_mod(partial_rows(b,cc,t,e,1100+b+cc+t+e))
                actual = 3*b*cc-rank
                expected = max(0,d-3*e)
                rec = dict(b=b,c=cc,t=t,E=e,corank=actual,expected=expected)
                result.append(rec)
                print(json.dumps(rec),flush=True)
    with open('prequadratic/triple/intermediate_diagnostics.json','w') as f:
        json.dump(dict(finite_controls_only=True,prime=MOD,cases=result),f,indent=2)
