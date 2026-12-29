# Three-factor near-unbalanced all-rank band via a 3×4 core

Status: proof in characteristic zero, with four parity determinants and four two-mark pole determinants computed exactly modulo 251. The arithmetic tables were evaluated in JavaScript modular elimination; the equivalent Python reproducer below is for future independent checking. Not Lean checked. No claim of literature priority. This proof adapts the paired-pole conormal method developed by the parallel four-factor lane, not the simpler special 3×b proof. No H3 closure or unchecked supplier assumption.

## Theorem

For vector dimensions 3≤a≤b, b≥4, put M=ab, L=a+b−2, R=M−L−1=(a−1)(b−1). Then for every c in
$
 R-\left\lfloor\frac{R}{L+1}\right\rfloor\le c\le R.
$
all secant varieties to the Segre product of P^(a−1), P^(b−1), P^(c−1) have expected dimension. This includes the entire strict strip c=R−1 for a,b in scope. The theorem at c=R overlaps the elementary seam/Friedland (5.11) plus lower floor; the interesting cases are all c<R. The format (3,3,3) is not covered: the core cannot fit, and it is a genuine exception. Factors of dimension 2 and larger c≥R are already covered by the exact independent-last-vector/determinantal argument. The shapes in the new band are balanced (c≤R=M−L−1 < M−L+1), and c>b: the lower bound equals ceil(RL/(L+1)), which is ≥2(b−1)(b+1)/(b+2)>b because R≥2(b−1), L≥b+1, and b²−2b−2>0 for b≥4. Thus neither balanced three-factor exception (3,4,4) nor (3, odd, odd with equal large factors) is in scope.

## 1. Tangent reduction and arithmetic

Let V=A⊗B, W=C^c, and let p_i be r independent nonzero rank-one vectors in V. Put S=span(p_i), Q=V/S, and U_i=(S+T_i)/S, where T_i=A⊗v_i+u_i⊗B for p_i=u_i⊗v_i. With nonzero last vectors w_i, the tangent sum at p_i⊗w_i contains S⊗W, and modulo S⊗W its image is the sum of U_i⊗w_i. This is the derivative of the sum of pure tensors.

For r=R or R+1, on a nonempty open of factor-vector tuples one has dim S=r and all dim U_i=L. Indeed, fix point i first; T_i has dimension L+1. Images of pure vectors in V/T_i span its dimension M−L−1=R, so one can choose all r−1 other pure points with independent images. For each i this yields a nonzero polynomial minor; multiply the finitely many minors for one tuple meeting every rank condition. In particular r=R+1 gives Q dimension L, hence every U_i=Q; since r≥c, choose w_i spanning W to get full tangent rank Mc.

For r=R, Q has dimension L+1 and U_i are hyperplanes. Sections 2–4 show that for general p_i, the intersection of any L+1 among U_i is zero. It suffices to exhibit one specialization with S dimension R and a designated set of L+1 U_i hyperplanes whose intersections are zero, then permute marks to get a nonempty open for any subset. On a chart with the chosen rank-R pure-point pivot and rank-L quotient tangent pivots, normal lines and their determinant are rational regular functions wherever these pivots are nonzero. Thus the desired condition is open, and finite intersection gives it simultaneously with the all-mark generic rank conditions. The other coordinate marks need not have max quotient rank at the specific construction.

Let k=R−c. For k=0 choose independent w_i. Otherwise k(L+1)≤R, so partition R points into k groups I of size ≥L+1. Assign each group a disjoint block W_I of dimension |I|−1 (sum dimensions R−k=c). Within a group take its last vectors to be a basis and the sum of that basis. The kernel of the map ⊕_{i∈I}U_i→Q⊗W_I consists exactly of vectors obtained from a single vector in ∩_{i∈I}U_i with signs according to the one relation (derive by equating coordinates of the chosen basis). It is zero, since the group has L+1 members. The tangent rank at r=R is therefore R(c+L). Computations:
$
 Mc-R(c+L)=R-k(L+1)\ge0,\qquad (R+1)(c+L)-Mc=L(k+1)>0.
$
If the first difference is zero, R is perfect. Otherwise R,R+1 are the floor and ceil critical ranks. Lower rank inheritance follows by deleting some of an independent collection of full tangent contributions; upper rank inheritance follows by adding points to a spanning collection. Characteristic-zero generic differential rank/Terracini gives the projective secant dimension as the attained affine rank minus one.

## 2. Retained coordinates, seed points, and normal formula

Use ordered vector-basis coordinates A=(1,A_1,A_2,x_A) and B=(1,B_1,B_2,B_3,x_B). Keep all 12 products of the first three A and first four B coordinates. For each A tail e keep its two products with the first two B coordinates, and for each B tail e keep its two products with the first two A coordinates. All kept coordinates are distinct. There are h=(a−3)+(b−4)=L−5 tails, hence 12+2h=2(L+1) kept coordinates. Choose every coordinate basis pure vector not kept as an extra point; their span S0 has dimension M−2(L+1). (This is nonnegative since a,b≥ the core dimensions.) The projected chart in V/S0 is, with row order core lexicographic then pairs,
$$
 F(v,x)=\big(p(v),(x_e,x_e s_{i(e)}(v))_e\big),\quad
 p=(1,A_1,A_2)\otimes(1,B_1,B_2,B_3),\quad s_A=B_1,\quad s_B=A_1.
$$
There are six core base v=B_j with tails zero, and one mark for each tail e with v=v_e, x_e=1 and every other tail zero. The seed count is 6+h=L+1, giving total M−2(L+1)+(L+1)=R marks. The six core p(B_j) are independent by §3 and each tail supplies a different nonzero pair, so total pure-point span has dimension R.

Let E be the 6-dimensional covector space annihilating the six core base vectors. The quotient dual Q* after all marks is represented uniquely by (ℓ,(ρ_e)) with ℓ∈E; the covector evaluation on the projected chart is
$$
 \Phi(F(v,x))=\ell(p(v))+\sum_e x_e[-\ell(p(v_e))+\rho_e(s_{i(e)}(v)-s_{i(e)}(v_e))].
$$
This follows by using the vanishing condition at each tail mark to solve the first coefficient of its two-coordinate block. For a base mark B_j, its quotient conormal line, when one-dimensional, has ℓ vanishing on all five core derivatives at B_j, and
$$
 \rho_e=\ell(p(v_e))/(s_{i(e)}(B_j)-s_{i(e)}(v_e)).
$$
For a tail f, its quotient conormal must satisfy
$$
 \ell(p(v_f))=0,\quad d(\ell\circ p)(v_f)+\rho_f\,ds_{i(f)}=0,\quad
 \rho_e=\ell(p(v_e))/(s_{i(e)}(v_f)-s_{i(e)}(v_e))\ (e\ne f).
$$
The last expressions apply off scalar collisions. The tail's own core constraints are that ℓ annihilates p(v_f) and the four derivatives tangent to its scalar's level set, with ρ_f then determined by the remaining derivative. ds_A=dB_1 and ds_B=dA_1 are constant nonzero. These formulas are simply elimination after differentiating the displayed chart. Radial directions are already in S, so chart derivatives give all quotient tangent directions.

## 3. Four parity starts, exact determinants

Core order v=(A1,A2,B1,B2,B3); fix all of the following integers:
~~~
B_1..B_6:
[67,4,27,18,9]
[2,31,38,31,60]
[65,64,23,2,17]
[24,31,14,21,12]
[21,14,55,58,15]
[66,1,52,67,64]
v_A=[27,2,53,50,5]
v_B=[4,5,50,35,52]
~~~
A singleton is reserved iff the number of tails of its type is odd. For each bitmask of retained singleton types (A bit 0, B bit 1), let L0=5+number of retained types. Form A0,…,A_(L0) as the L0+1 values of F in order (six base, then singleton marks by ascending type). In the vector space of size 2(L0+1)L0, consider the square matrix with columns in this exact order:

* Each mark i in order, all A_i⊗e_j in increasing j=0,…,L0−1.
* Each mark i in order, all ∂_s F_i⊗w_i with s in order (A1,A2,B1,B2,B3,tails by type), and w_i=e_i for i<L0, w_(L0)=∑_j e_j.

Rows are F coordinates first (core product lexicographic, then each tail pair), last factor coordinates second. Computed determinant residues:
~~~
mask     0   1    2    3
det     49  110  126   48   modulo 251
~~~
All A1 and all B1 coordinates in the eight listed marks are respectively distinct, so no undesired cross denominator vanishes. A nonzero determinant implies the first-column block has rank (L0+1)L0, therefore the A_i are independent. In the quotient by that block all remaining columns are independent, so each local quotient tangent has dimension L0 and the single-relation map is injective. By §1 this means the L0+1 resulting conormal lines are independent. In particular the parity matrix (normal rows in any basis of E plus singleton columns) has nonzero determinant. This argument also supplies one-dimensional admissible core ℓ spaces for every retained row via the elimination formulas with nonzero denominators.

## 4. Arbitrarily many further tails: two independent poles per pair

Pair all other tails within type. Give two marks of each pair core variables at the same value of s_A or s_B as appropriate initially. Their remaining coordinates can be chosen independently. For each orientation require the 12 columns p(B_1),…,p(B_6), p(v_f), the four core ∂_j p(v_f) for derivative indices j different from its scalar coordinate, and p(v_e) to be independent. This yields a one-dimensional admissible core ℓ at each endpoint with nonzero value on the other. These are nonzero polynomials on the affine space with one shared scalar coordinate: explicit witness determinant residues modulo 251 in the listed orientation and reverse are
~~~
type A (same B1) endpoints:
  [5,7,11,13,17], [19,23,11,29,31] : 203,36
type B (same A1) endpoints:
  [37,5,7,11,13], [37,17,19,23,29] : 83,232.
~~~
For any finite number of pairs, take the product of the four types of nonzero conditions (each pair uses disjoint variables) and all required exclusions of cross scalar equalities, including no same-type equality between different pairs, no other-type equality within each pair, and no equality with a fixed base/singleton where a formula has a denominator. Each excluded equality is a nonzero polynomial: within a pair fixing one scalar leaves its other scalar free separately, and between pairs the scalar variables are independent. Hence choose one rational assignment in this nonempty product-open simultaneously.

In every pair change the scalar coordinate of its second endpoint by ε. For nonzero generic ε all denominators are nonzero, and the selected core ℓ line and own coefficients ρ_f vary regularly at ε=0, after normalizing on a nonzero cofactor pivot. Only the two entries at that pair's opposite rows/columns have a pole, of order one, with opposite sign denominators ±ε and nonzero leading coefficient, precisely the other-point evaluations proved above. This applies at once to all pairs, by the exclusions. In the full matrix of L+1 conormal rows in columns E and all ρ, all spike positions are disjoint by rows and columns. With m pairs, the coefficient of ε^(−2m) in its determinant must select all 2m pole cells; all other choices have lower pole order. The leftover minor is exactly the fixed parity conormal determinant (up to the chosen nonzero normalizations), since the core constraints and coefficients on reserved singleton columns are unaffected by adding new tails. Thus that leading coefficient is the parity determinant times the product of nonzero residues, up to sign, and is nonzero. Equivalently, multiply each paired row by ε, reorder pair rows and columns, and evaluate at ε=0: the lower-left block vanishes, the lower-right block is a permuted diagonal of nonzero residues, and the upper-left block is the parity determinant. This second formulation avoids formal Laurent contexts. A nonzero rational function of ε has a rational nonzero evaluation away from finitely many poles, establishing the designated L+1 independent hyperplane conormals. This proves the hypothesis in §1 for all a,b without a size-dependent finite case assumption.

## 5. Reproducer (equivalent to executed modular arithmetic, not Lean)

The small checker below uses the literal coordinate/column order already specified. No external packages. It checks only the eight finite premises, not the infinite result by brute force. Integer factors can be obtained by clearing denominators in the rational specializations; no certificate source depends on H3 or on an unverified count.

~~~python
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
~~~

## 6. Remaining and references

This leaves the interval c<R−floor(R/(L+1)) except other known independently handled families. It is the precise conormal band, not a proof of arbitrary c with multiple relations per mark group. For future Lean, encode the product rule and single-circuit kernel lemma from §1, prove the coordinate projection and conormal elimination, verify the finite matrix minors by a small audited modular checker, and then prove a rational-function leading coefficient lemma (or replace denominator poles by row/col rescaling and a block-diagonal evaluation at ε=0). The first general shortcut's arithmetic is exact and independent of user H3 pauses.

Primary context: Abo–Ottaviani–Peterson, https://arxiv.org/pdf/math/0607191 (Terracini and open problem §6); CGG, https://arxiv.org/pdf/math/0609054 (exact unbalanced overlaps); Friedland, https://arxiv.org/pdf/0805.3777 (critical boundary, generic rank and floor smallness); four-factor team conormal proof supplied the paired-pole architecture, and the coordinate restriction/tables above are independently adapted for two first factors. No assumptions are made about currently verified formal prerequisites.
