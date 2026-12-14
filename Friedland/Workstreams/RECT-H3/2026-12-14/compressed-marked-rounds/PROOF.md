# RECT-H3: compressed marked rounds and rank-stratified unmarked interpolation

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Exact scope 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), D=2abc+1, fixed common integer factors before universal T. Partial unconditional paper proof, not closure. Research baseline 97046633e2bfa32efcc147e7faf167e350aa1999; compare from e01fd3b781276780435942ffb8c40ade6da1be2d: 15 commits, 17 changed paths, none under Friedland. Prior mixed strip lemma at 30fb4aae83978f1d9e04583fd6a597683845d960; prior marked-zero result e01fd3b... . Official reduction PR #186426 merged at 2bebd586f54a0a8c17f33664078a15ab4026038f; H3.R1.H1 proved, H3.R1.H2 open on live problem page. No H2 or official repository changes.

## Theorem
Let A,d>=2, 1<=n<=min(B,Ad), q=Ad-n, p=max(0,q-A-d+2), B'=B-n, q=kd+j, 0<=j<d. Define
- U=B'*ceil(q/d), except that U=ceil(B'*q/d) also suffices if k>=1 and A-k-d+1>=j>0.
- M=ceil(ceil(p/(d-1))*n*(d-1)/d) if n>=d, otherwise M=n*ceil(p/(d-1)).
Then n actual full tangents and t actual extra third arms span A x B x d whenever t>=U+M. This is unconditional for all these dimensions. If q=0 then t=0 suffices. A necessary bound is t>=ceil((B'q+np)/d), and also t>=B' if q>0. In particular when d divides n and d-1 divides p, n>=d, the displayed sufficient bound attains the dimension lower bound exactly. The same is true in other cases where the integer bounds coincide.

## 1. Exact column conormal
For generic points, normalize the n independent B factors to f_i. Write a conormal as bilinear forms F_i on X x Z (dim X=A, dim Z=d). Every column lies in U0={F:F(x_l,z_l)=0 for all n marks}. Generic dimension q follows since decomposable evaluations span the dual of every subspace of bilinear forms. A marked column i additionally has F_i(x_i,-)=0 and F_i(-,z_i)=0. The other n-1 rank-one cuts on the (A-1)x(d-1) quotient yield dimension p generically. All these generic conditions coexist on the same irreducible factor parameter space. This proves the dimension lower bound; a common annihilator of the t extra B factors on the B' unmarked coordinates times any nonzero F in U0 proves the second lower bound.

## 2. Marked round compression
Let s=ceil(p/(d-1)). Choose s common generic vectors X_l in X. Vanishing of F_i(X_l,-) for every l kills each marked column: after quotienting by x_i and the s X_l, and by z_i on Z, the residual ambient dimension is max(0,A-1-s)*(d-1)<=n-1; the other n-1 generic rank-one cuts kill it. This open condition holds simultaneously for every marked i. If s=0 nothing to do. Otherwise s<=A-1. At these s rounds the vectors T_li=F_i(X_l,-) lie in H_i={v in Z*:v(z_i)=0}. It is enough to recover the whole s-by-n array by actual rank-one evaluations. When n<d use sn coordinate evaluations. For n>=d the prior mixed lemma gives exactly ceil(sn(d-1)/d) evaluations, with x factors in span(X_l), y supported on marked B coordinates. For completeness the construction follows.

Partition s rows into d-rows and a remainder of size h<=d; rounding adds only in the last piece. For one h-by-n piece let g=floor(hn/d). Choose full-spark u_i in C^h, i<g, and v_i in C^n with support (id+l) mod n, 0<=l<d, all listed coefficients nonzero. Every column occurs in at most h supports; Hall follows from counting d edges per left vertex and at most h per right vertex. Therefore the v_i can be made independent (the matching monomial in a minor is nonzero). Complete to basis v_i of C^n, with bilinear dual y_i. For i<g take a basis of u_i^perp as x evaluations with y_i; for i>=g take all coordinate x. The number is hn-g. Any surviving array is sum_{i<g}u_i v_i^T lambda_i with covectors lambda_i in Z*. The i-th column constraint says sum over its incident labels of v_l(i)u_l lambda_l(z_i)=0. At most h such u_l are independent, hence lambda_l vanishes on the d z_i in its support. Generic z_i are full-spark and lambda_l=0. This proves exact mixed compression with no numerical certificate. Applying it to the s common X_l gives M above, not s*ceil(n(d-1)/d); the latter can lose one rounding per round.

## 3. Unmarked columns: ordinary bound and uniform Grassmann interpolation
Ordinary separate evaluation: ceil(q/d) generic X vectors kill U0, since after quotienting X by their span the n generic rank-one cuts act on a space of dimension <=n. If q=0 no evaluations. This gives the first expression for U, and is optimal on the unmarked subsystem when d divides q or 0<q<=d.

For the improvement let q=kd+j with k>=1, 0<j<d and A-k-d+1>=j. For generic marks and every rank l between 1 and min(A,d), the projective rank <=l locus in U0 has dimension at most l(A+d-l)-1-n (negative means empty). Indeed, the projective determinantal variety has dimension l(A+d-l)-1; for any fixed nonzero F each mark pair F(x_i,z_i)=0 is a genuine hypersurface and costs one dimension in the incidence. The generic fiber dimension bound gives the claim simultaneously for finitely many l.

Claim: for *every* subspace W<=U0 of dimension <=kd, some k-dimensional L<=X has injective restriction W->Hom(L,Z*). For nonzero F of rank l with L in ker F, the locus of such L in Gr(k,X) has codimension kl, or is empty. If l=d the projective W has dimension <=kd-1. If l<d, the rank-stratum bound is strictly below kl: l(A+d-l)-n<=kl is equivalent, using n=Ad-kd-j, to (d-l)(A-k-l)>=j, which follows from A-k-d+1>=j. The finite union of incidences thus projects into a proper subset of Gr(k,X). This proves the uniform claim for all W, with generic U0 fixed first. It does NOT assume a full minimum rank d; lower-rank forms are allowed.

At a generic common x0 the evaluation E:U0->Z* is onto, since imposing F(x0,-)=0 reduces the ambient dimension to (A-1)d and the n generic cuts leave q-d dimensions. Let H=ceil(B'j/d). Assign ideal coordinate j-planes L_i in Z* by consecutive cyclic slots among d coordinates (each coordinate used at most H times). Choose full-spark h_i in C^H. The subspaces h_i tensor L_i have direct sum. For B'=0 omit this step. Replace them one at a time by actual evaluation images: let S_i={v:h_i tensor v belongs to the sum of all other current subspaces}. Since L_i intersects S_i trivially, dim S_i<=d-j. Consequently W_i=E^{-1}(S_i) has dimension <=q-j=kd. By the uniform claim choose k individual X evaluations on column i killing W_i injectively. Their residual K_i intersects W_i trivially; hence E is injective on K_i and E(K_i) intersects S_i trivially. Replacing L_i by E(K_i) maintains directness. After every replacement use H evaluations at x0 with coefficients h_i on unmarked columns. Directness implies all residual K_i vanish. Total kB'+H=ceil(B'q/d). This proves the improved bound without a new conjecture. The unmarked extra arms and marked extra arms are disjoint in B-support; their required generic conditions on the same marks can be intersected. The theorem follows.

## 4. Exact H3 application
Permute axes to A,B,C and split C into blocks d_i, allocate n_i points to block i, sum n_i<=r. Outside points contribute r-n_i actual d_i-arms. Use the above local sufficient bound or other proved local bounds. Each local full-rank condition is nonempty polynomial-open in the same block-supported parameter space; local witnesses may be different but the opens intersect. Spare points can be added in any block, promoting an extra arm to a full tangent without losing span. A nonzero abc-minor of the original Jacobian has total degree <=2abc, so repeated univariate interpolation on {0,...,2abc} for each factor produces the official integer witness, with correct quantifier order. No use of unproved H2.
Examples: (6,8,14), r=26, axes (6,14,8), two (d,n)=(4,13) blocks; (7,9,15), r=33, axes (7,15,9), three (3,11) blocks. Both obey the theorem directly. For the second q=10,p=2,k=3,j=1; A-k-d+1=2>=1, U=ceil(4*10/3)=14, M=ceil(11*2/3)=8, U+M=22=r-n. For (6,14,4,13): q=11,p=3, U=3, M=10, total 13=r-n.

## 5. Executed independent verification and limits
Literal shared-factor Jacobians modulo 1009: 16/16 full with the compressed marked construction and, where applicable, packed unmarked construction. Eight cases hit the dimension lower bound and were deficient one arm below. Selected (A,B,d,n): (6,14,3,9) t=21 rank 252, (9,16,4,16) t=36 rank 576, (10,15,3,13) t=38 rank 450 (packed), (11,18,5,17) t=90 rank 990; (14,24,4,21) t=138 rank 1344 (packed). Direct block-supported global Jacobians: (6,14,8) rank 672; (7,15,9) rank 945; (7,10,9) rank 630. One initial test tuple had n>B and was rejected by indexing before any rank claim; replaced by valid tuple (14,24,4,21), all final tests succeeded. Local numerical verification is only regression testing of the general proof. Selected prior block rules from e01fd3b... coverage.py comparison on 4<=a<=b<=20, all strict c: 16320 total, old 6157, new 6912, +755 all a>=5. Not overall progress or novelty count. No full H3, arbitrary residue core or all intermediate-overmark optimality yet. No Lean, official checker, submission, or whole-repository storage guard run; new-file path and size policy only. Literature priority unestablished.

## Reproducible new bound (Python)
```python
def cd(x,y): return (x+y-1)//y
def bound(A,B,d,n):
    assert A>=2 and d>=2 and 1<=n<=min(B,A*d)
    q=A*d-n; p=max(0,q-A-d+2); k,j=divmod(q,d)
    U=(B-n)*cd(q,d)
    if k and j and A-k-d+1>=j: U=cd((B-n)*q,d)
    M=cd(cd(p,d-1)*n*(d-1),d) if n>=d else n*cd(p,d-1)
    return U+M
assert bound(6,14,4,13)==13
assert bound(7,15,3,11)==22
assert bound(10,15,3,13)==38
assert bound(11,18,5,17)==90
```

References: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; https://github.com/lefttosolve2/open-math-agents/pull/186426 .
