"""Exact stress test of nonzero actual cut increments in abstract vector polynomial flags.
Not a tangent rank calculation or proof of genericity over characteristic zero.
"""
import random

def rref(rows, n, p):
    rows = [[x % p for x in row] for row in rows]
    piv = []
    for j in range(n):
        k = len(piv)
        h = next((u for u in range(k, len(rows)) if rows[u][j]), None)
        if h is None:
            continue
        rows[k], rows[h] = rows[h], rows[k]
        inv = pow(rows[k][j], -1, p)
        row = rows[k] = [x*inv % p for x in rows[k]]
        for u in range(len(rows)):
            if u != k and rows[u][j]:
                z = rows[u][j]
                rows[u] = [(x-z*y) % p for x, y in zip(rows[u], row)]
        piv.append(j)
    return rows[:len(piv)], piv

def null(rows, n, p):
    m, piv = rref(rows, n, p)
    result = []
    for j in set(range(n))-set(piv):
        x = [0]*n
        x[j] = 1
        for k, i in enumerate(piv):
            x[i] = -m[k][j] % p
        result.append(x)
    return result

def dot(a, b, p):
    return sum(x*y for x, y in zip(a,b)) % p

def check(w, d, p):
    # P is w copies of polynomials of degree <=d; P_i is vanishing at node i.
    rng = random.Random(41000*w+100*d+p)
    n = w*(d+1)
    r = n+5
    f = []
    for i in range(1,r+1):
        row = []
        for _ in range(w):
            g = [0]+[rng.randrange(p) for _ in range(d)]+[0]
            row.extend((a-i*b)%p for a,b in zip(g,g[1:]))
        f.append(row)
    assert len(rref(f, n, p)[1]) == n
    def val(g, i):
        return [dot(g[j*(d+1):(j+1)*(d+1)], [pow(i,k,p) for k in range(d+1)], p) for j in range(w)]
    assert all(not any(val(g, i)) for i,g in enumerate(f,1))
    tau = []
    for v in range(w):
        z = list(range(v+1, r+1))
        test = []
        for i in z:
            block = null([val(g,i) for g in f[:v]],w,p)
            assert len(block)==w-v
            for h in block:
                test.append([y*pow(i,k,p)%p for y in h for k in range(d+1)])
        rank = len(rref(test,n,p)[1])
        tau.append(n-rank-v)
        assert tau[-1] == v
    # Last cut code L' and its multipliers (x-z_j)^{-1} from each selected mark.
    L = list(map(list, zip(*test)))
    assert len(rref(L,len(z),p)[1]) == rank
    for j in range(1,w):
        c = [pow(i-j,-1,p) for i in z]
        moved = [[x*y%p for x,y in zip(c,row)] for row in L]
        assert len(rref(L+moved,len(z),p)[1]) == rank+1
    return tau, rank

for p in (1009,1013):
    for w,d in ((3,2),(4,2),(5,3)):
        tau,e = check(w,d,p)
        print("GF",p,"w",w,"degree",d,"tau",tau,"final rank",e)
