P = 251
BASE = [[67,4,27,18,9], [2,31,38,31,60], [65,64,23,2,17],
        [24,31,14,21,12], [21,14,55,58,15], [66,1,52,67,64]]
SINGLE = [[27,2,53,50,5], [4,5,50,35,52]]
PAIRS = [[[5,7,11,13,17], [19,23,11,29,31]],
         [[37,5,7,11,13], [37,17,19,23,29]]]
SCALAR_COORD = [2, 0]

def kron(u, v):
    return [x*y % P for x in u for y in v]

def projected_with_derivatives(u, types):
    a = [1, *u[:2]]
    b = [1, *u[2:5]]
    f = kron(a,b)
    d = [[(B if i == s+1 else 0) if s < 2 else
          (A if s < 5 and j == s-1 else 0)
          for i,A in enumerate(a) for j,B in enumerate(b)]
         for s in range(len(u))]
    for e,kind in enumerate(types):
        j = SCALAR_COORD[kind]
        x, scalar = u[5+e],u[j]
        f += [x, x*scalar % P]
        for s in range(len(u)):
            d[s] += [int(s == 5+e), scalar if s == 5+e else (x if s == j else 0)]
    return f,d

def det_columns(cols):
    assert len(cols) == len(cols[0])
    mat = [list(row) for row in zip(*cols)]
    value = 1
    for i in range(len(mat)):
        j = next((j for j in range(i,len(mat)) if mat[j][i] % P), None)
        if j is None:
            return 0
        if j != i:
            mat[i],mat[j] = mat[j],mat[i]
            value = -value
        a = mat[i][i] % P
        value = value*a % P
        inv = pow(a,-1,P)
        for k in range(i+1,len(mat)):
            q = mat[k][i]*inv % P
            if q:
                for l in range(i+1,len(mat)):
                    mat[k][l] = (mat[k][l]-q*mat[i][l]) % P
                mat[k][i] = 0
    return value % P

def parity(mask):
    types = [t for t in range(2) if mask >> t & 1]
    h = len(types)
    L0 = 5+h
    us = [u+[0]*h for u in BASE] + [
        SINGLE[t]+[int(j==i) for j in range(h)] for i,t in enumerate(types)]
    data = [projected_with_derivatives(u,types) for u in us]
    basis = [[int(j==k) for k in range(L0)] for j in range(L0)]
    cols = [kron(f,e) for f,_ in data for e in basis]
    cols += [kron(v,basis[i] if i<L0 else [1]*L0)
             for i,(_,derivs) in enumerate(data) for v in derivs]
    return det_columns(cols)

def poles(kind):
    u,v = PAIRS[kind]
    j = SCALAR_COORD[kind]
    assert u[j] == v[j]
    fixed = [projected_with_derivatives(b,[])[0] for b in BASE]
    out = []
    for a,b in [(u,v),(v,u)]:
        x, derivs = projected_with_derivatives(a,[])
        y,_ = projected_with_derivatives(b,[])
        out.append(det_columns(fixed+[x]+[q for i,q in enumerate(derivs) if i!=j]+[y]))
    return out

for j in SCALAR_COORD:
    assert len({q[j] for q in BASE+SINGLE}) == 8
assert [parity(m) for m in range(4)] == [49,110,126,48]
assert [poles(k) for k in range(2)] == [[203,36],[83,232]]
print("Parity and pole determinants exact mod 251.")
