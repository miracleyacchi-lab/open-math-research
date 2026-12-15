# Full-rank graph cutoff for actual Gale witness spans

**M, primary proof is self-contained.** Read both ledgers at 464a8ea (latest observed main 725b58d); inputs to the Gale corollaries, not the graph theorem itself, are `omitted-label-and-gale-displacement/{OMITTED_IDENTITY,GRASSMANN_NORMAL}.md` and `contact-planes-and-global-negative-peeling/CONTACT_PLANES.md` under Friedland/Workstreams/RECT-H3/2026-12-15. No construction, finite rank check, or assumption of generic abstract coefficients. This gives explicit direct noncontained exclusions conditional on contact dimensions, not a global H3 proof.

## 1. The graph cutoff

Fix integers a≥2, b≥a, 1≤r≤ab, e≥1, put \(N=ab\), \(E=N-r\), \(C_0=(ae)^2\). For generic \(r\) pairs \(([x_i],[y_i])\in\mathbb P^{a-1}\times\mathbb P^{b-1}\), suppose an \(e\)-plane \(\Lambda\subset (A\otimes B)^*\) annihilates every radial \(x_i\otimes y_i\) and contains, for each label i, a form \(G_i\) of rank exactly \(a-1\) separately singular at i. It is enough that the number of singular-witness labels (possibly a selected subset) exceeds \(C_0\); the radial hypothesis still uses all r labels. Then \(e\ge a\) and necessarily
\[
0\ \le\ eC_0+\binom a2 b-(a-1)r+(e-a)E.                    \tag{G}
\]

### The correct parameter: kernel on \(A\otimes\mathbb C^e\), not arbitrary old columns

Identify \(\Lambda\) with a fixed parameter space \(U=\mathbb C^e\) by any basis. The forms give \(T:A\otimes U\to B^*\), with kernel \(D\); as \(D\) varies over any allowable dimension its Grassmann parameter dimension is ≤\(C_0\). Write \(Q=(A\otimes U)/D\); for a fixed \(D\), \(T\) corresponds to an injective linear map \(Q\to B^*\), of parameter dimension \(\dim(Q)b\). Rank and left-kernel conditions on \(T(-,u)\) depend only on \(D\), not on the injective map into \(B^*\).

Consider the graph of pairs \(([u],[x])\) such that \(T(-,u)\) has rank \(a-1\) and the unique projective first kernel is \([x]\). One may define it purely in terms of the quotient map \(A\otimes U\to Q\). Its image in first x-space must be dense for a generic R_0-tuple admitting such a graph: otherwise the per-\(D\) image has dimension at most \(a-2\), giving total parameter dimension at most \(C_0+R_0(a-2)<R_0(a-1)\) for the R_0 singular-witness labels. This argument concerns constructible sets stratified by \(D\); existence of \([u]\) of rank \(a-1\) is a constructible condition by projecting the incidence defined by linear equations and minors.

At general \(x\) put \(\delta=\dim(x\otimes U+D)/D\), the maximum dimension of this span. The first-kernel witnesses over \(x\) are a nonempty open subset of the projectivization of the linear space \(\{u:x\otimes u\in D\}\), hence have dimension \(e-\delta-1\). Those generic fibers are irreducible and form an open of a projective bundle over a dense open of x-space. The graph component dominating first space has dimension \(a+e-\delta-2\). Its map to u-space is injective since rank \(a-1\) gives a unique first kernel. Let \(V\subset\mathbb P(U)\) be the closure of its image, and put \(m=\dim V+1=a+e-\delta-1\). Then \(V\) is irreducible, its rational kernel map to x-space is dominant, and \(a\le m\le e\). In particular \(e\ge a\). Write \(k=e-m=\delta-a+1\), so \(0\le k\le e-a\).

### A polynomial lower bound on \(\dim D\)

Compress \(Q\) to any auxiliary \((a-1)\)-space preserving the rank of \(T(-,u)\) at some point of the dominant graph, hence on its dense open. This compression is only a proof device for the fixed given \(D\), not a parameter chosen in the incidence count. The \(a\) signed maximal minors of the resulting \((a-1)\times a\) matrix give homogeneous functions \(\phi_i(u)\) on the affine cone over \(V\), proportional to the coordinates of its first kernel. The \(\phi_i\) are linearly independent over \(\mathbb C\) because that kernel map dominates \(\mathbb P(A)\).

Choose \(m\) linear coordinates \(z_1,\ldots,z_m\) on this cone algebraically independent, using a generic linear projection whose restriction to \(V\) is finite onto \(\mathbb P^{m-1}\) (project from a linear center disjoint from \(V\); ampleness of the hyperplane line bundle precludes a positive-dimensional complete fiber). Its function field is a finite extension of \(\mathbb C(z_1,\ldots,z_m)\). Pick any vector-space basis over that field, express the \(a\) functions \(\phi_i\) in it, and multiply all by one nonzero common polynomial denominator. Thus represent them as \(a\) independent polynomial module vectors in \(z\). Row-reduce over constants to have distinct leading module monomials in any compatible term order. Multiplying each by all \(z_j\) gives \(ma\) leading terms counted with multiplicity. For any two distinct leading monomials, their two sets of m one-variable prolongations have at most one overlap: if \(w_1 z_j=w_2 z_l\), their quotient determines the unique unequal pair of variables. Distinct module components do not collide. Hence there are at least \(ma-\binom a2\) distinct leading module monomials in these products, and that many independent functions \(z_j\phi_i\). Multiplication by the common nonzero denominator did not change their independence.

Every vector \(u\otimes x(u)\) on the graph belongs to \(D\). The linear coordinate functions of these vectors include all \(z_j\phi_i(u)\) on using the homogeneous rational lift; rescaling the representative never changes constant linear dependence of the coordinates. This proves
\[
                 \dim D\ge ma-\binom a2,\qquad
                 \dim Q\le ak+\binom a2.                         \tag{1}
\]
There is no assumption that actual witness coefficients are generic in \(\mathbb P(U)\); \(V\) may be proper and its function field may be a nontrivial finite extension of the chosen rational field.

### Full radial constraints and the count

For each fixed \(D\), the locus of first \(x\) at which \(\dim(x\otimes U+D)/D<\delta\) is proper. The rank strata in \(D\) are constructible (use coefficients of minors to classify the maximum rank over \(x\)). Therefore for generic first \(r\)-tuples, at most \(C_0\) labels can be exceptional for **any** \(D\): imposing that a specified set of \(C_0+1\) first labels belongs to a moving proper set of this type costs \(C_0+1\) dimensions, more than the \(D\) parameter count. Union over all subsets and rank strata is finite. At every other label, the radial condition on **all** forms of \(\Lambda\) puts its \(y_i\) in the annihilator of \(T(x_i\otimes U)\), codimension \(\delta=a-1+k\) in second projective space (or impossible). This is why we do not introduce \(r\) witness-parameter choices in the final count. Combined first and second dimensions of the allowed pairs, with the choice of D and map from Q, are therefore below the generic dimension unless
\[
 0\le C_0+\dim(Q)b-(r-C_0)\delta
 \le eC_0+\binom a2 b-(a-1)r+kE .
\]
Use \(k\le e-a\), \(E\ge0\) to get (G). In present applications \(r<N\); if desired state \(r≤ab\) explicitly for (G). This is a uniform obstruction over \(\Lambda\) depending arbitrarily on all raw pairs, not a generic-\(\Lambda\) result.

In strict H3 let \(d=E-L\). Then (G) is
\[
 0\le
  \left[e-a-\binom{a-1}{2}\right]b
       +(e-1)(a-2+d)+e(ae)^2.                                  \tag{2}
\]
For \(d\le b-a+1\), every nonzero form in each genuine conormal \(K_i\) has rank exactly \(a-1\): after own-axis deletion, rank-deficient matrices have codimension \(b-a+1\), and \(r-1=(a-1)(b-1)-d\) independent generic rank-one radial points annihilate no such form by the usual projective rank-variety dimension count. To verify without assuming generic linear spaces: for each projective rank-deficient form the old products on its zero locus each cost one dimension; rank-deficient locus dimension \( (a-1)(b-1)-(b-a+1)-1 \le r-2\) is smaller than the number \(r-1\) of old constraints. This is valid simultaneously fixing any own label. Hence in this regime a generic actual right conormal support with \(P_i\ne0\) at every label, or an omitted coefficient span meeting all genuine \(K_i\), must satisfy (2). For fixed \(a,d\), wide \(b\), the minimal possible \(e\) is at least \(a+\binom{a-1}{2}\). In particular a5→11, a6→16, a7→22 (necessary, not guaranteed attainable).

## 2. Combination with actual omitted-label compression

Suppose a generic noncontained defect \(p<c\), notation \(S=P^\perp=\sum J_i\), \(H=E-p\), \(m=\dim J_i\), \(j=\dim B_i-m\), \(B_i=S\cap U_i\), \(w=p-s=L-m-j\), \(s=\dim(P\cap K_i)\), \(u=H-m\). The pinned movement inequality gives
\[
             u\le (r-c)m/(c-w)\le (r-c)m/(c-L+m)
\]
for \(c>L\). Use actual \(S_i=B_i\) in the pinned OMITTED_IDENTITY, not an abstract independent family. Choose an integer \(t\) and \(M=1\) with \(2t<\min(b,r-t)\) and first projection of \(B_i\) nonzero; by the pinned long-lift proof the selected lifts are independent modulo selected radials. If
\[
        t(d-u)>E(u+1),
\]
then its gate (A) holds because \(H_0=H-(m+j)+1\le u+1\) and \(z-w_Z=d-u+j\ge d-u\). The resulting admissible coefficient plane has dimension
\[
1\le e\le\left\lfloor\frac{tw}{p}\right\rfloor+1=:e_0.
\]
By actual omitted identity plus generic old-label symmetry, all omitted coefficients are nonzero in their true \(K_i\). Their span is also the span of selected coefficients (radial expansion direction; reverse by selected-lift independence modulo selected radials). Each selected block contributes a nonzero by selected-block symmetry, so this same e-plane meets every genuine \(K_i\). Accordingly if (2) is strictly negative at \(e_0\), it is negative for all smaller e (all positive terms increase with e), giving contradiction by §1. If \(e_0<a\) the initial cutoff already contradicts. First projection of B_i is automatic when \(j>0\), because the Hessian vanishes on a wholly pure second arm.

Two concrete fixed-ratio consequences (strictly infinite analytic ranges, not whole H3):

* \(a=5,\ c=13b/5,\ b\ge10^6,\ 5\mid b\). No generic noncontained candidate with \(m\le4\) and nonzero first projection of \(B_i\). Indeed \((r-c)/(c-L)\le((91/90)b+1)/((8/5)b-3)\) gives \(u\le2\). Also \((25/18)b-1\le E\le(25/18)b+4\). Set \(t=11\), so \(11(d-2)-3E=8E-11b-55>0\). \(p\ge E-6,\ w\le L\), giving \(t w/p<8\) and \(e_0\le8\). At \(e=8\), (2) upper bound is \(-5b/18+12828<0\). \(d\le b-a+1\) in this width.
* \(a=6,\ c=69b/20,\ b\ge10^6,\ 20\mid b\). No generic noncontained candidate with \(m\le8\) and nonzero first projection of \(B_i\). Here \((r-c)/(c-L)\le((2139/1780)b+1)/((49/20)b-4)\) gives \(u\le3\). \((120/89)b-1\le E\le(120/89)b+5\). Use \(t=16\); \(16(d-3)-4E=12E-16b-112>0\). \(p\ge E-11,\ w\le L\) give \(16w/p<12\), \(e_0\le12\). Upper bound (2) at 12 is \(-15b/89+62263<0\). Same rank hypothesis.

A simple separate application: if any actual family has \(w=p-s\) so small that some \(e\le p\) has \(e>w\), a generic e-subplane of \(P\) meets every \(P_i\) (Grassmann lower bound \(e+s-p=e-w>0\)), regardless of some being nongeneric intersections. Apply (2) to \(e=w+1\) whenever its numerical margin holds. Thus for small \(d,b\) growing, necessary \(w\ge a+\binom{a-1}{2}-1\). This concerns true right support codimension at each label.

Unresolved: first projection \(B_i=0\) on the A side (pure second) is not handled by the long-lift application; high m also remains in these examples. Do not claim entire formats have been excluded or a general integer-lattice witness. Goal is direct obstruction inequalities in new small-axis regimes.
