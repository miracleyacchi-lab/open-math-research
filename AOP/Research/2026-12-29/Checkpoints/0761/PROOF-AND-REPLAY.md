# Exact geometry prerequisites and structured m=6 witness for uniform mixed rank-one family
Status: paper-level proofs for listed prerequisite theorems and exactly one finite specialization. No Lean verification; no claim of complete AOP or of the uniform family for m≥9.

## 1. Family and arithmetic

Let m=3k, k≥2, a=m−1=3k−1, c=d=2m+1. Consider vector dimensions (d,a,a,c). The affine tangent dimension is D=d+L=6m−3, where L=2(a−1)+(c−1)=4m−4. The ambient dimension N=d·a²c satisfies N−1 divisible by D, and the critical subgeneric point count is s=(N−1)/D=m(2m²−m−2)/3. Thus room +1. Let M=a²c, H=M−s, g=2k−1, h=ak−1. Then
- d·g=kL−1;
- 6g=L−2;
- H=akL−g=hL+(L−g);
- q=L−g=5g+2.
This gives split d=6+(d−6) with t_L=(6H−2)/L=6h+5 and t_R=s−t_L=(d−6)h+(5k−4). The two rooms are +2 and −1. In fact all first same-sign splits along any axis are blocked: with split axis width x0, room +1 implies x0·(M_axis−s)≡1 modulo L_axis=D−x0; all axes satisfy x0≤L_axis. A proper dim x between 1 and x0−1 cannot give a child room 0 or 1 since invertibility forces x≡0 or x0 mod L_axis. See CP0755 for the general bounded mixed-loss theorem.

## 2. Ordinary-core independence is unconditional

For the 3-factor core W=K^a⊗K^a⊗K^c over an algebraically closed characteristic-zero field, h+1=ak full affine Segre tangents at general pure points are independent. This is much weaker than full core nondefectivity at its critical rank and does not assume H3 or AOP.

Split the first factor K^a into k−1 blocks of dimension 3 and one block of dimension 2, giving k blocks. Place exactly a points in every block, their first-factor marks in that block and their other two coordinates in K^a and K^c. Analyze one chosen block E of dimension x∈{2,3}. The local dimension required is the sum of a full tangent dimensions x+a+c−2 from the points in E and a(k−1) whole-E directional spaces E⊗q at the core coordinates q of the outside points. This is the standard Segre tangent specialization (Abo–Ottaviani–Peterson, https://arxiv.org/pdf/math/0607191, §3), used here by direct coordinate proof.

For a witness for this one block, its a tangent points are (l_i,e_i,f_i), i=1,...,a, with l_i nonzero and pairwise nonproportional in E. Index tensor cells by (i,j) in K^a×K^c. The diagonal cell (i,i) receives all of E from tangent i; a nondiagonal cell (i,j), i,j≤a, receives two different lines K l_i, K l_j; a cell (i,ℓ), ℓ>a, receives K l_i only. These are the full lists of contributions. Every tangent is therefore independent of the others: count its radial/E columns and remaining basis replacements, each collision is between distinct lines in one cell.

On the quotient by these full tangents, use outside points q=(e_i+e_j)⊗f_ℓ with i,j distinct and ℓ>a, disjoint row pairs for each fixed ℓ. The map from E into the two cell quotients E/K l_i ⊕ E/K l_j is v↦(v,v), injective since the lines intersect in zero. Different row pairs and ℓ have disjoint cell support, so all these auxiliary E-fibers are mutually independent. There are (c−a)floor(a/2)=(a+3)floor(a/2)≥a(k−1) such fibers, since floor(a/2)≥k−1. Thus we can assign the required auxiliary points and witness all local expected columns independent.

Each chosen block has such a witness, possibly with a different choice of the other points. The actual parameter space for all marked points is the irreducible product of nonzero-vector spaces, with the first factor restricted to its assigned block and the other factors unrestricted. Full rank of each block's actual tangent-plus-auxiliary map is a nonempty Zariski-open condition in that same parameter space. Intersect the finitely many opens. The full initial tangent image splits into these block contributions: each point contributes its own block's x+a+c−2 columns and (a−x) across other blocks. Their total dimension is ak(2a+c−2), exactly the expected independent tangent dimension at h+1 points. Deleting one point proves the corresponding statement at h. This is an unconditional, ordinary core proof for all k≥2.

## 3. Full ordinary slots and surjective endpoint tangent projections are unconditional

Choose s generic pure core points in W (label all ordinary and extra sites distinctly), let S be their span, and let Wbar=W/S. Nondegeneracy of the Segre guarantees dim S=s since s≤M. Assign h ordinary core sites to each of d split-axis basis marks e_i. Write A_i⊂Wbar for the span of their projected core tangents, and Q_i=Wbar/A_i. A generic h-tangent span in W has dimension h(L+1) by Section 2. Add the remaining s−h generic pure points one by one; whichever proper linear subspace is spanned, the Segre is not contained in it. Hence until ambient dimension is reached the rank increases by one per point on a nonempty open. This gives rank s+hL=M−q, hence dim A_i=hL and dim Q_i=q.

For any extra core point x whose reduced tangent B_x is used in an edge, the h ordinary tangents plus that one's tangent are independent by Section 2 (h+1 core points). Add the remaining s−h−1 generic pure points. Since s+(h+1)L ≥ M, the full ambient is spanned. Therefore the actual projection B_x→Q_i is surjective, and dim B_x=L from the corresponding one-tangent independence statement with simple points (s+L≤M). All these assertions are rank-open conditions in the SAME irreducible core parameter space, so hold simultaneously for the finitely many slots, edge points, and endpoints. They do not prove the relative rank of tied endpoint matrices.

## 4. Exact five- and six-edge path consumer; conditional remaining geometry

Place h ordinary points in each slot e_i. The five left extra points have split-axis marks e_j−e_{j+1}, j=1,...,5, so all six left slots are used. Let B_j be actual reduced core tangent at edge j and f_j:B_j→Q_j, b_j:B_j→Q_{j+1} its actual projections. Over Wbar after quotienting away ordinary blocks, the extra tangent map is P_t for t=5:
    (f_1 z_1, f_2 z_2−b_1 z_1, ..., f_t z_t−b_{t−1} z_{t−1}, −b_t z_t).
This definition also applies to any t≤6 path.

By Section 3, each f_j,b_j is surjective, both source L and target q. The projection of P_t to its FIRST t rows is surjective by successive solving, and has kernel isomorphic to ⊕_{j=1}^t ker f_j. For chosen right inverses c_j of f_j, recurrence on a kernel tuple is z_1=u_1, z_j=u_j+c_j(b_{j−1}z_{j−1}), u_j∈ker f_j. There are tg free dimensions, each ker f_j of dimension g. Write Θ_t for the actual terminal map −b_t z_t on this kernel. Thus rank(P_t)=tq+rank(Θ_t). Both ker and coker are isomorphic to ker/coker Θ_t, with terminal-row representatives for coker. No arbitrary generic matrix replacement is justified: the f_j and b_j depend on the same physical B_j and Q_i.

For the five path, q=5g+2. Its expected independence is equivalent to injective Θ_5, coker dimension 2. For the six path, dimensions 6g→5g+2. For k≥2, g≥3, expected surjectivity is equivalent to surjective Θ_6, kernel dimension g−2. These two ranks are still conditional for all m≥9.

Donor combinatorics: d_R=d−6=6k−5 slots and 5k−4 extra donor sites. Partition them into k−2 disjoint five-edge side paths (6 slots each) and one six-edge central path (7 slots). Their number of slots and edges is exact. If all five-path transfers are injective and the central six-path transfer is surjective, side paths each have coker dimension 2 and central kernel dimension g−2=2k−3. Add additional components to each central edge's actual split-axis mark, supported on terminal slot(s) of side paths. The joint extra map is then block triangular, with central and side path blocks unchanged. Its rank gain is exactly the rank of a physical coupling map Γ from the central kernel to the direct sum of the side cokernels. Surjectivity of Γ (target dimension 2(k−2)=g−3) suffices to get donor surjectivity and a one-dimensional donor relation. Since side paths are injective, each lift of that remaining central relation into side domains is unique; ordinary components then are also unique by independence. THIS Γ condition is a further unresolved geometric condition, not a consequence of endpoint projection surjectivity.

Final receiver repair: for a complete donor relation z across its ordinary and extra sites, move a single donor split mark by a scalar multiple of the terminal receiver basis vector e_6. The receiver coker is identified with Q_6/im Θ_5. The exact triangular quotient theorem (CP0755) says this move repairs the remaining rank-one defect iff the corresponding projected core tangent component of z is nonzero in that cokernel. Any such nonzero component suffices. It is necessary to verify this independently from the donor coupling rank.

## 5. m=6 exact fixed structured geometry (not a generic dense split)

Take m=6,k=2: (d,a,a,c)=(13,5,5,13), s=128, h=9, L=20, H=197, q=17, g=3. Left width 6 with 59 points; right width 7 with 69. Each of 13 slots receives 9 ordinary points, left receives five-edge path, right receives six-edge path. The central side coupling is vacuous because k−2=0. This actual path specialization was evaluated over F_1009. Exact results:
- S rank128; Wbar dim197.
- Every ordinary slot rank180 / coker17.
- Every extra tangent dim20; all adjacent projection ranks17.
- Physical left P_5 rank100 (102×100); Θ_5 rank15 (17×15).
- Physical right P_6 rank119 (119×120); Θ_6 rank17 (17×18).
- Left coker dimension2; right relation dimension1.
- Moving any extra donor site along receiver terminal e_5 (0-based) gives nonzero coker gain, with values listed in the log. No simultaneous common shear is claimed.
- Exact split rank 13·128 +13·9·20+100+119=4223; rank after one move4224, equal expected s(d+L)=4224, ambient4225.

Every coordinate and move is an integer (lift field residues as integers, with physical e_j−e_{j+1} signs). All quotient operations calculate actual finite-field tangent span dimensions by the exact rank lemmas above. Thus existence of this finite-field full-expected minor implies existence of a nonzero integral minor at the same integer coordinates, and therefore full expected rank in characteristic zero. Terracini gives the subgeneric rank result. Deleting points gives every lower rank: at rank128 the full (128·33)-column tangent spaces are independent, so subsets stay independent. Adding one pure point outside the proper 4224-dimensional span gives ambient rank4225 (pure tensors span the ambient), so ranks≥129 fill. Consequently this one format (5,5,13,13) is mathematically resolved at all ranks. No larger family claimed.

This is an exact finite-field diagnostic (Python with numpy only for integer storage/operations), not floating-point probability. Intermediate integer products are bounded: core product ≤1008^3; matrix products sum ≤325 terms ≤1008², except small matrices; modulo reduces before every product chain. All fit signed int64. Code checks dimensions and ranks, and actual transfer and repair. Runtime environment numpy 2.3.5; invoked as `python3 verify_uniform_m6_paths.py`, exit 0, arithmetic-only. Reproduce via source below, LF, final newline, no delimiter bytes. SHA256: 6ad862f2d3a5e985f1c9f5297036169f271de321764c104b77a52dbcc12112e5.

## Exact source
```python
#!/usr/bin/env python3
"""Exact finite-field specialization of uniform m=6 mixed-path state.

Python/numpy int64; all operations are exact integer arithmetic modulo prime.
No randomized search; fixed LCG seed 42. Indexing 0-based.
"""
import numpy as np
from itertools import product

P = 1009
DIMS = (5,5,13)
L = 20
H = 197
h = 9
g = 3
q = 17
d = 13
s = 128

def rref(src):
    a = np.asarray(src, dtype=np.int64).copy() % P
    m, n = a.shape
    pivots = []
    det = 1
    for j in range(n):
        i = len(pivots)
        if i == m:
            break
        ix = np.flatnonzero(a[i:, j])
        if len(ix)==0:
            continue
        k = i+int(ix[0])
        if k != i:
            a[[i,k]] = a[[k,i]]
            det = -det
        v = int(a[i,j])
        det = det*v % P
        a[i,j:] = a[i,j:]*pow(v,-1,P) % P
        factors = a[:,j].copy()
        factors[i] = 0
        a[:,j:] = (a[:,j:] - factors[:,None]*a[i,j:][None,:]) % P
        pivots.append(j)
    return a, pivots, det if m==n==len(pivots) else 0

def rank(a):
    return len(rref(a)[1])

def kernel(a):
    rr,piv,_ = rref(a)
    free = sorted(set(range(a.shape[1]))-set(piv))
    z = np.zeros((len(free), a.shape[1]),dtype=np.int64)
    z[:,free] = np.eye(len(free),dtype=np.int64)
    z[:,piv] = -rr[:len(piv),free].T % P
    assert np.all(a @ z.T % P == 0)
    return z

def source():
    state=42
    def draw():
        nonlocal state
        state=(1664525*state+1013904223)%(1<<32)
        return 1+state%1008
    pts=[]
    for i in range(s):
        pts.append([[1]+[draw() for _ in range(n-1)] for n in DIMS])
    return pts

def physical_core(point, pos=None):
    # Cartesian tensor entries, last coordinate fastest. pos = (axis, replacement basis index)
    facs=[np.array(f,dtype=np.int64) for f in point]
    if pos is not None:
        a,j=pos
        facs[a] = np.eye(DIMS[a],dtype=np.int64)[j]
    v = np.einsum('i,j,k->ijk',*facs)
    return v.reshape(-1) % P

pts = source()
S = np.array([physical_core(p) for p in pts])
SR, SP, _ = rref(S)
assert len(SP)==s
SF = sorted(set(range(S.shape[1]))-set(SP))
assert len(SF)==H
print("S rank:", len(SP), "Wbar:",len(SF))
def quotient(v):
    return (v[:,SF]-v[:,SP] @ SR[:,SF])%P
U = []
for p in pts:
    ts = [physical_core(p,(i,j)) for i,n in enumerate(DIMS) for j in range(1,n)]
    U.append(quotient(np.array(ts)))
assert all(x.shape==(L,H) for x in U)

# Ordinary slot j receives exactly sites j*h .. (j+1)*h-1. Remaining sites
# 117..121 are the left path, 122..127 the right path.
O=[]
Q=[]
for j in range(d):
    A = np.concatenate(U[j*h:(j+1)*h],axis=0)
    N = kernel(A)
    assert N.shape==(q,H)
    O.append(A)
    Q.append(N)
print("ordinary slots",len(Q),"rank/ann",h*L,q)
assert all(rank(v)==L for v in U[d*h:])

def physical_path(slot0, t, point0):
    mat=np.zeros(((t+1)*q,t*L),dtype=np.int64)
    for j in range(t):
        f = Q[slot0+j] @ U[point0+j].T % P
        b = Q[slot0+j+1] @ U[point0+j].T % P
        assert rank(f)==rank(b)==q
        mat[j*q:(j+1)*q,j*L:(j+1)*L]=f
        mat[(j+1)*q:(j+2)*q,j*L:(j+1)*L]=-b%P
    pre=mat[:-q]
    assert rank(pre)==t*q
    z=kernel(pre)
    assert z.shape==(t*g,t*L)
    theta=mat[-q:]@z.T%P
    tr=rank(theta)
    full=rank(mat)
    assert full==t*q+tr
    print("path",t,"theta",theta.shape,"rank",tr,"full",mat.shape,full)
    return mat

ML = physical_path(0,5,117)
MR = physical_path(6,6,122)
assert rank(ML)==100 and rank(MR)==119
KL = kernel(ML.T)
KR = kernel(MR)
assert KL.shape==(2,102) and KR.shape==(1,120)
print("left coker / right kernel",KL.shape,KR.shape)
repair=[]
for j in range(6):
    z=KR[0,j*L:(j+1)*L]
    v=Q[5]@U[122+j].T@z % P
    # evaluate displacement in the final left e_5 coordinate
    gain=KL[:,-q:]@v%P
    repair.append(gain.tolist())
print("single-site final-left-coordinate repair:",repair)
assert any(any(v) for v in repair)
pre=d*s+d*h*L+rank(ML)+rank(MR)
assert pre==4223
print("full parent affine tangent rank: split",pre,"repaired",pre+1,
      "expected",s*(d+L), "ambient",d*np.prod(DIMS))
```

## Exact stdout (exit 0)
```
S rank: 128 Wbar: 197
ordinary slots 13 rank/ann 180 17
path 5 theta (17, 15) rank 15 full (102, 100) 100
path 6 theta (17, 18) rank 17 full (119, 120) 119
left coker / right kernel (2, 102) (1, 120)
single-site final-left-coordinate repair: [[371, 133], [738, 819], [408, 557], [13, 678], [321, 72], [537, 924]]
full parent affine tangent rank: split 4223 repaired 4224 expected 4224 ambient 4225
```

## Remaining work / limits
For k≥3, need genuine uniform five/six-edge transfer proofs on the common pure-core configuration, central donor coupling and final receiver separation. Do not infer them from individual endpoint surjectivity, genericity of an abstract matrix, or the m=6 case. In particular a naive nested induction preserving all old ordinary sites and old S has an obstruction: adding many ordinary sites with precisely one new core coordinate gives new tangent fibers in the old core, while old slot may have only q_old free dimensions. Placing all new ordinary sites in sectors with at least two new axes makes their own tangents collide (two small fixed new factor widths severely limit independent pure tangents). This is a caution on naive inductive witness design, not impossibility of the actual theorem.

No official submission, no H3 changes, no direct Git writes from this read-only environment. Root handles durable checkpoint and independent replay.
