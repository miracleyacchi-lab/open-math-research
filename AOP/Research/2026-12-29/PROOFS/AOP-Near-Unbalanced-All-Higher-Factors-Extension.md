# Arbitrary-order extension of the opposite-star near-unbalanced band

This extends the shared four-factor proof (AOP-4-Four-Factor-Near-Unbalanced-Proof.md) to arbitrary k≥4. It relies on its analytic argument and replays its 8 old parity residues inside the enlarged 16-row table below. New finite parity and D-pole determinants evaluated by exact Gaussian elimination mod 251 in JavaScript; Python reproducer below is equivalent but not run here. No Lean check, no source code writes to the old project, no new-by-literature claim.

## Theorem and proof architecture

Take k≥4 nontrivial vector dimensions d_1,…,d_(k−1),c all ≥2, and choose any three of the preceding k−1 axes for the binary core. Put N=∏_(i<k) d_i, S=∑_(i<k)(d_i−1), R=N−S−1. Then all secants have expected dimension whenever

    R−floor(R/(S+1)) ≤ c ≤ R.

This applies beyond the four-factor case. If sorted, c exceeds all preceding vector dimensions automatically: for m=max_(i<k) d_i, S≥m+1 and R≥3m−2. The R bound is attained for 3 preceding dimensions (m,2,2); increasing any dimension or adding another nontrivial preceding factor increases R (if adding d≥2, change in R=(d−1)(N−1)>0). Therefore the lower c bound equals ceil(RS/(S+1))≥(3m−2)(m+1)/(m+2)>m. The shapes are balanced and outside the prior four-factor exceptions.

Use the precise quotient-tangent reduction, generic all-mark rank, subset-conormal open intersection, one-circuit-per-group construction, and critical rank arithmetic of §1 of the four-factor proof. They work unchanged on any preceding Segre, since its affine tangent dimension is S+1 and pure tensors span the vector tensor product. Only the core/tail construction for a designated S+1 independent conormal lines needs extension.

As before keep the 8 binary cube coordinates of three chosen preceding axes, setting all other axes' coordinates to their index zero. For tails of the three core axes, retain two coordinates just as in the opposite-star method: tail index on its own axis, with both other binary entries 0 or both 1, all noncore axes index zero. For a tail e of any noncore preceding axis, retain two coordinates in which that axis varies at its tail index and the three binary coordinates are 000 or 111, while all other noncore axes have index zero. This introduces one common tail type D regardless of the number of noncore factors; pair tails of type D even when they belong to different noncore axes. Every retained coordinate is unique and the total is 8+2(S−3)=2(S+1). All excluded coordinates become distinct extra coordinate pure points, whose span is S0. In the all-first-factor-coordinate-1 chart the projected pure vector in V/S0 is precisely

    F(A,B,C,x) = ((1,A)⊗(1,B)⊗(1,C), (x_e, x_e s_type(e))_e),
    s_A=BC, s_B=AC, s_C=AB, s_D=ABC.

Thus four base marks and one mark per tail give S+1 seeds and N−2(S+1) extras, total R. The generic dimensional and single-circuit conditions require only the surviving coordinates (the extras and the seeds independently span S; zeroed coordinates affect no tangent after quotienting). The four-factor quotient dual parameterization and its conormal row formulas apply for all four scalar types without modification. The partial derivatives for s_D are (BC,AC,AB).

## Fixed parity starts and D-pole extension

Reuse core bases B=[[1,1,5],[4,32,12],[42,23,16],[44,39,34]] and singleton core marks for A,B,C, namely [41,19,22], [1,19,34], [26,10,33]. Add the D singleton [15,48,11]. At all eight listed core tuples each of the four scalar profiles is pairwise distinct as integers. Reserve exactly one singleton iff the total number of tails of its corresponding type is odd. Use the prescribed matrix in §3 of the four-factor proof (rows core then pairs then last coordinate, columns pure-point tensor standard last basis first, local derivatives with last directions e_i and all-ones final convention second), extending tail order by D. For the 16 singleton bitmasks A,B,C,D bits 0,1,2,3, the modular determinants are:

~~~
mask  0  1  2   3   4    5    6    7   8   9  10  11  12   13   14  15
det  78  7  9  214  221  122  149  201  54  38  67  98  55  183  160 84
~~~

The A/B/C pair poles, and their oriented determinants 138,105,53,216,101,174 mod 251, are unchanged from §4 of the four-factor proof. For type D endpoints choose triples with common nonzero product ABC. The parameter space of D pairs on the all-nonzero chart is irreducible: freely choose nonzero A,B,C,A',B', and set C'=ABC/(A'B'). Derivatives along a level of ABC have basis A∂A−B∂B, A∂A−C∂C (at any nonzero triple). The oriented core determinant consists of four base core p(B_j), p(v_f), these two differentiated core columns, and p(v_e). For endpoints [2,3,5] and [1,2,15], with products both 30, the oriented residues are 203 and 12; hence both determinants are nonzero rational functions on this same irreducible pair space. The three other type scalar values differ between the two endpoints (BC:15 versus30, AC:10 versus15, AB:6 versus2), so all within-pair exclusions are proper. For independent pairs, each of s_A,s_B,s_C,s_D is nonconstant on each pair parameter space (including the old A/B/C pair choices by their two free parameters), and hence all unintended cross-pair, base, singleton scalar equality equations are proper. Products of the pertinent numerators/pivot conditions yield a nonempty rational open.

Perturb the C coordinate of the second D mark by ε; the product changes by A'B' ε with A'B' nonzero, so the opposite cross-coefficients have simple poles with nonzero residues. The own derivatives and core support remain regular by the oriented minors. No other coefficients acquire poles, by exclusions. The determinant after multiplying each paired row by ε, then taking ε=0, is nonzero: after reordering pair columns/rows its pair block is a permuted diagonal of nonzero residues, its lower-left block is zero, and upper-left is the parity minor. This restates the leading-term argument of the four-factor proof and avoids needing formal Laurent series. Thus all S+1 seed conormals are independent. The exact generic-open + circuit proof yields the entire claimed band.

Combining this with AOP-2-Three-Factor-Near-Unbalanced-Conormal-Band.md gives the same all-order band for every k≥3 outside the explicit 3×3 prefix exception. If some factor d_i=1, first omit it before choosing core. If k=3 and the smallest remaining dimension is 2, use the exact determinantal classification rather than this construction.

## Compact Python reproducer of parity and type-D poles

Retained-coordinate list and modular elimination are completely explicit; this checker does not numerically extrapolate the infinite proof.

~~~python
P=251
B=[[1,1,5],[4,32,12],[42,23,16],[44,39,34]]
V=[[41,19,22],[1,19,34],[26,10,33],[15,48,11]]

def kron(x,y):
    return [a*b % P for a in x for b in y]

def scalars(v):
    a,b,c=v
    return [b*c,a*c,a*b,a*b*c]

def F_and_derivatives(u,types):
    a,b,c,*x=u
    core=kron(kron([1,a],[1,b]),[1,c])
    d=[kron(kron([0,1],[1,b]),[1,c]),
       kron(kron([1,a],[0,1]),[1,c]),
       kron(kron([1,a],[1,b]),[0,1])]+[[0]*8 for _ in x]
    s=scalars([a,b,c])
    ds=[[0,c,b],[c,0,a],[b,a,0],[b*c,a*c,a*b]]
    for e,t in enumerate(types):
        core.extend([x[e],x[e]*s[t] % P])
        for j in range(len(u)):
            d[j].extend([int(j==3+e), s[t] % P if j==3+e else
                         ((x[e]*ds[t][j]) % P if j<3 else 0)])
    return core,d

def det_columns(cols):
    assert len(cols)==len(cols[0])
    mat=[list(z) for z in zip(*cols)]
    value=1
    for i in range(len(mat)):
        j=next((j for j in range(i,len(mat)) if mat[j][i] % P),None)
        if j is None:
            return 0
        if j!=i:
            mat[i],mat[j]=mat[j],mat[i]
            value=-value
        a=mat[i][i] % P
        value=value*a % P
        inv=pow(a,-1,P)
        for k in range(i+1,len(mat)):
            q=mat[k][i]*inv % P
            if q:
                for l in range(i+1,len(mat)):
                    mat[k][l]=(mat[k][l]-q*mat[i][l]) % P
                mat[k][i]=0
    return value % P

def parity(mask):
    types=[i for i in range(4) if mask >> i & 1]
    h=len(types)
    S0=3+h
    inputs=[u+[0]*h for u in B]+[
        V[t]+[int(i==j) for j in range(h)] for i,t in enumerate(types)]
    data=[F_and_derivatives(u,types) for u in inputs]
    basis=[[int(i==j) for j in range(S0)] for i in range(S0)]
    cols=[kron(f,e) for f,_ in data for e in basis]
    cols += [kron(v,basis[i] if i<S0 else [1]*S0)
             for i,(_,d) in enumerate(data) for v in d]
    return det_columns(cols)

def pole_D(f,e):
    a,b,c=f
    pf,d=F_and_derivatives(f,[])
    pe,_=F_and_derivatives(e,[])
    dx=[(a*x-b*y)%P for x,y in zip(d[0],d[1])]
    dy=[(a*x-c*y)%P for x,y in zip(d[0],d[2])]
    cols=[F_and_derivatives(v,[])[0] for v in B]+[pf,dx,dy,pe]
    return det_columns(cols)

for j in range(4):
    assert len({scalars(v)[j] for v in B+V})==8
assert [parity(m) for m in range(16)]==[78,7,9,214,221,122,149,201,54,38,67,98,55,183,160,84]
x,y=[2,3,5],[1,2,15]
assert scalars(x)[3]==scalars(y)[3]
assert all(scalars(x)[j]!=scalars(y)[j] for j in range(3))
assert [pole_D(x,y),pole_D(y,x)]==[203,12]
print("All 16 parity residues and both D-pole residues exact mod 251.")
~~~

Primary mathematical context: Abo–Ottaviani–Peterson https://arxiv.org/pdf/math/0607191 (particularly §4 and Q6.6), CGG https://arxiv.org/pdf/math/0609054 (known unbalanced). This extension is not an AOP proof below the stated band. No external code or formally verified stock was assumed.
