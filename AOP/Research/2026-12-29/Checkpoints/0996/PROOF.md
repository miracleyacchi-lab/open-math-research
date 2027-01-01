# Complete finite boundary (3,4,C) t>C, n=t+w<=6, C>=4; true (3,4,4) defect upper

Paper-level exact marked rank with seven fixed actual physical witnesses and algebraic proof of nontrivial upper. No general AOP/Lean. For C>=4,t>C,n=t+w<=6:
- C4,t5,w0: exact affine rank 44 if u=v=0; 47 if u=1,v=0; full48 otherwise (i.e. u>=2 or v>=1).
- C4,t5,w1: full48 all u,v.
- C4,t6,w0: full48 all u,v.
- C5,t6,w0: full60 all u,v.
These exhaust integer cases because C>=4,t>C,n<=6. For n>=7 previously accepted CP0941 high-scalar theorem source 7274eb9905416b278b5b1a918f7e1772b013428215e8514abdef414599abdb74, r=(12−n)_+<=5, b=(C−t)_+=0, gives full. C=1 matrix, C=2 binary permutation, C=3 permute (3,3,4) CP0950. No assertion based on a failed modular witness.

## 1. Actual ordinary upper rank44 for (3,4,4), t5

Use standard explicit Koszul flattening: for A dim3,B=C dim4, T∈A⊗B⊗C define K_T:A⊗B*→Λ² A⊗C by linear extension for pure tensor a⊗b⊗c, sending u⊗φ to (a∧u)⊗φ(b)c. For each nonzero pure tensor K has rank2, because wedge(a,-) rank2 and scalar φ(b) maps to one C direction. Therefore sum of at most five pure tensors satisfies rank K<=10, and polynomial minors vanish in its Zariski closure. Choose basis of A, denote T's three 4x4 B*→C matrix slices T0,T1,T2. Up to signs and ordering of wedge output K is 3x3 block matrix
    [ 0, −T2, T1; T2, 0, −T0; −T1, T0, 0 ].
On open set det T0!=0, apply invertible basis transformation of C to set T0=I, T1=X, T2=Y. The lower-right 8×8 block [0,−I;I,0] invertible; Schur complement of it in K is plus/minus [X,Y] (multiplication of original blocks). Thus rank K =8+rank[X,Y]. The five-secant affine cone in this open is contained in rank[X,Y]<=2.

Restrict also to X having four distinct eigenvalues, a nonempty open condition. For each such X, conjugate X,Y simultaneously to make X diagonal with distinct lambda_i. Commutator has zero diagonal, and offdiagonal entries (lambda_i−lambda_j)Y_{ij}, invertible coordinate scaling of the 12 offdiagonal variables; the four diagonal entries of Y unrestricted. Need dim of zero-diagonal 4×4 matrices of rank<=2 at most8. For rank2 write M=UV with U 4×2,V2×4 full rank. Four constraints M_ii=0 are exactly u_i·v_i=0 (row i of U and col i of V, both two-dimensional) in four separate disjoint variable pairs. For each pair one nonzero bilinear equation in four variables defines dimension3 (e.g. if u_i nonzero then v_i one scalar degree of freedom and u_i two; u_i0 case dimension2). Total solution dimension<=12. On full rank2 locus, each factorization fiber is ALL GL2 changes of intermediate basis, dim4 (U gives basis for fixed M column space, V then unique). Hence image dimension<=8 by dimension-of-fibers. Rank1 zero diagonal factorization u∈F^4,v∈F^4 gives four equations u_i v_i=0, dimension<=4 and nonzero scalar factorization fiber dim1 (rank0 trivial), image<=3. Thus overall dimension<=8. Consequently Y fiber for fixed distinct-spectrum X has dim<=8+4=12, pair (X,Y) dim<=16+12=28. T0 invertible free dim16, so five-secant in this open has affine dimension<=44.

This open intersects actual sums of at most five pure tensors: take T0=I, X diagonal with distinct lambdas, Y any diagonal, namely sum of four pure tensors (one extra zero allowed in affine cone). The Zariski closure of sums of five pure tensors irreducible (image closure polynomial map from irreducible actual factor-parameter product). Thus nonempty intersection with open dense there, dimension bound44 applies to entire irreducible cone. In characteristic zero generic tangent Jacobian affine rank of the parametrization equals image dimension (usual differential/dimension theorem, equivalently affine Terracini). Thus true generic ordinary span rank<=44, not 45 raw expected. Adding any one actual first-factor aux gives at most3 additional dims, so u1,v=w0 rank<=47. This proves necessary exact upper independently of finite-field nonattainment.

## 2. Actual lower witnesses and all marked extensions by inclusion

WITNESSES.json stores seven literal profiles and all independent actual marks. Full ordinary tangent row reconstruction in producer uses every replacement along all true factors; independent verifier uses affine chart ordinary own pure plus other-basis replacements (original pivots all first0), exactly raw ordinary t(C+5) columns. Aux uses actual all basis full varying-fiber columns. GF1009 exact ranks:
    C4,t5,u0,v0,w0: 44 (upper44 §1)
    C4,t5,u1,v0,w0: 47 (upper47)
    C4,t5,u2,v0,w0: 48
    C4,t5,u0,v1,w0: 48
    C4,t5,u0,v0,w1: 48
    C4,t6,u0,v0,w0: 48
    C5,t6,u0,v0,w0: 60.
Each lower lifts by nonzero modular minor of literal integer marks. Full ambient upper for latter five. Any componentwise increase in nonnegative aux counts after full witness retains full rank by appending genuine labels; likewise if any of u>=2,v>=1,w>=1 at C4,t5 full. Thus all boundary marked inputs classified. True defects only first two relative to nominal raw/ambient in this t>C residual; t5 u0 actual44, raw45; t5 u1 actual47, raw48. All exact.

No protected editions or external facts necessary for self-contained Koszul bound; no reliance on broader unproved AOP. Finite actual profiles, original seed and raw rank log saved, independent affine-chart exact replay. No H3 changes.
