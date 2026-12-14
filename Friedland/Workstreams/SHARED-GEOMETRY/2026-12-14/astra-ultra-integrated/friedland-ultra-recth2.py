"""Exact independent pole-chart controls. Python 3.10+ and NumPy, no floats."""
from random import Random
import numpy as np

M = 65521
assert all(M % i for i in range(2, 257))
rng = Random(20261214)

def mat(n, m):
    return np.array([[rng.randrange(M) for _ in range(m)] for _ in range(n)],
                    dtype=np.int64)

def eye(n):
    return np.eye(n, dtype=np.int64)

def inv(x):
    return np.array([pow(int(y), -1, M) for y in x], dtype=np.int64)

def reduce(a, cols=None):
    a = a.copy() % M
    n, m = a.shape
    piv = []
    for j in range(m if cols is None else cols):
        t = len(piv)
        nz = np.flatnonzero(a[t:, j])
        if not len(nz):
            continue
        i = t + int(nz[0])
        a[[t, i]] = a[[i, t]]
        a[t, j:] = a[t, j:] * pow(int(a[t, j]), -1, M) % M
        rows = np.flatnonzero(a[:, j])
        rows = rows[rows != t]
        a[rows, j:] = (a[rows, j:] - a[rows, j, None] * a[t, j:]) % M
        piv.append(j)
        if t + 1 == n:
            break
    return a, piv

def rank(a):
    return len(reduce(a)[1])

def null(a):
    r, p = reduce(a)
    f = [i for i in range(a.shape[1]) if i not in p]
    v = np.zeros((a.shape[1], len(f)), dtype=np.int64)
    v[f] = eye(len(f))
    v[p] = -r[:, f] % M
    assert not np.any(a @ v % M)
    return v

def solve(a, b):
    r, p = reduce(np.c_[a, b], a.shape[1])
    assert len(p) == len(a)
    v = mat(a.shape[1], b.shape[1])
    v[p] = 0
    v[p] = (r[:, a.shape[1]:] - r[:, :a.shape[1]] @ v) % M
    assert not np.any((a @ v - b) % M)
    return v

def check(G, a, B, D):
    A, C = G + a, B - D
    q, b, p, T = 5*A + 2*G, 3*A + G, 4*B + D, 3*B + D
    k = 1 + (G+a-1)//a
    assert p <= q and k*a <= 2*G and 0 < a <= G and C > 0
    assert A*D - G*B == p - (q*T + p*(b+1) - 3*b*T) <= p
    nodes = np.array(rng.sample(range(1, M), q + k + 1), dtype=np.int64)
    s, lams = nodes[:q], nodes[q:]
    r = s[:p]
    U = mat(q, A)
    W = [mat(G, a) for _ in range(k)]
    z = np.zeros((A, A), dtype=np.int64)
    moment = np.hstack([v[:, None]*U % M for v in (inv(s), s**0, s, s*s % M)])
    upper = solve(moment.T, np.block([[eye(A), z], [z, z], [z, z], [z, eye(A)]])).T
    pole = [inv(s-l)[:, None]*U % M for l in lams]
    prescr = np.hstack([moment, pole[0]] + [v[:, G:] for v in pole[1:]])
    prescribed = np.hstack([np.zeros((G, 4*A), dtype=np.int64), eye(G),
                            np.zeros((G, a), dtype=np.int64)] + W)
    lower = solve(prescr.T, prescribed.T).T
    P = np.vstack([upper, lower])
    assert rank(np.vstack([P, P*s])) == 4*A+2*G
    beta, gamma = mat(p, B), mat(p, D)
    E = np.hstack([v[:, None]*beta % M for v in (inv(r), r**0, r, r*r % M)]
                  + [inv(r)[:, None]*gamma % M])
    V = solve(E.T, eye(p))[:, 4*B:]
    Q = beta.T
    N = [(Q*inv(r-l)) @ V % M for l in lams]
    assert rank(N[0]) == D
    quotient = null(N[0].T).T
    project = sum(np.kron(w, quotient @ n % M) for w, n in zip(W, N[1:])) % M
    target = min(a*D, G*C)
    assert rank(project) == target
    diag = np.einsum('ij,ik->ijk', U[:p, G:], V).reshape(p, -1) % M
    assert rank(np.vstack([project, diag])) == a*D
    # Check the finite second pole step, including uncontrolled columns.
    eta, delta, eps = 13, 17, 19
    repair = sum((1 if j == 0 else eta) * np.kron(lower @ pole[j] % M, n)
                 for j, n in enumerate(N)) % M
    assert rank(repair) == min(A*D, G*B)
    diag_all = np.einsum('ij,ik->ijk', U[:p], V).reshape(p, -1) % M
    assert rank(np.vstack([repair, diag_all])) == A*D
    # Direct original conormal test. M2=Y F2 Z^t; on the shared diagonal
    # M2=0, elsewhere M1=-(K .* M2) from the two label equations.
    Y, Z = null(P), null(Q)
    w = (np.array([pow(int(x), 5, M) for x in s], dtype=np.int64) - inv(s)
         + delta*(inv(s-lams[0]) + eta*sum(inv(s-l) for l in lams[1:]))) % M
    K = np.zeros((q, p), dtype=np.int64)
    for i in range(q):
        for j in range(p):
            if i != j:
                K[i, j] = (s[i]+s[j]+eps*(w[i]-w[j])*pow(int(s[i]-s[j]), -1, M)) % M
    tests = [np.einsum('ij,ik->ijk', Y[:p], Z).reshape(p, -1)]
    tests.extend(np.kron((P*K[:, j]) @ Y % M, Z[j]) for j in range(p))
    tests.extend(np.kron(Y[i], (Q*K[i]) @ Z % M) for i in range(q))
    # Rank by exact elimination. The equation count may exceed b*T.
    actual = rank(np.vstack(tests) % M)
    assert actual == b*T
    print(f"(b,T;q,p)=({b},{T};{q},{p}) k={k} projected={target}/{a*D}"
          f" residual={a*D-target} repair={rank(repair)} conormal={actual}/{b*T}")

if __name__ == "__main__":
    check(3, 1, 5, 4)   # NarrowChart, a nonzero residual, two unowned labels.
    check(3, 1, 6, 2)   # C>D and p=q.
    check(4, 2, 8, 6)   # p=q, positive residual; ka=2G is not required.

