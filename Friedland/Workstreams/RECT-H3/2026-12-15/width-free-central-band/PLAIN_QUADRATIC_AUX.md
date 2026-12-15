# All upper first-center residues via rank-stratified transfer to plain receivers

**M.** In strict H3 write \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L,\ \sigma=rL-cE\). Assume
\[
 a\ge5,\qquad d=b-1+\delta,\quad 1\le\delta\le a-4,\qquad
 \alpha=a-1-\delta,\quad v=\lfloor L/\alpha\rfloor\ge a+1 .
\]
Then **every** corresponding \(c\) has full critical tangent rank. In particular the entire band \(b\le d\le L-3\) is covered for \(b\ge a(a-2)\), including the largest \(c\) at each deficit, because \(\alpha\le a-2\) and \(b+a-2\ge(a-2)(a+1)\). This sharpens the earlier above-center gates. The proof uses the actual \(P=R+Q_2\) graph of ABOVE_CENTER.md at main 34770430655d38a8b3b86dc7c76d74c161e3ba4f, with different group allocations and a global coupling.

## 1. Actual source and plain receiver

Write \(s=L-\alpha v\in[0,\alpha-1]\), so \(E=2L-\alpha\), and take
\[
         T=2c-r,\qquad J=c-vT,\qquad n=2v-1,\qquad h=v-1 .
\]
Then \(T+1>(r-1)(\alpha-1)/(E+1)>0\), so \(T\ge0\). Also \(\alpha J-sT=\sigma\ge0\). Use \(T\) source blocks with \(n\) labels and \(h\) Gale rows each, plus \(J\) plain receivers with two labels and one row each. This gives \(r=Tn+2J\) labels and \(r-c=Th+J\) Gale rows. The source excess \(nd-hE=s\); the plain receiver deficit \(E-2d=\alpha\). We will use ranks of transfers, not just these counts.

As usual a local witness only needs one source and one prescribed receiver \(p,q\) on distinct labels. They fit on \(b\) distinguished coordinates, since \(b-(2v+1)=(\alpha-2)v+s-a+1>0\). Let \(y_j\) denote the coordinate second marks, \(\beta(y_j)=1\), and \(x_j=w_j e_1+w_j^2 e_2+e_3\) the corresponding first marks. For the source take \(t_i\) all \(n\)-th roots of unity and put \(w_i=t_i^v\); all powers are distinct as \(\gcd(n,v)=1\). Choose the other \(w_j\) freely with all values distinct. The source right code \(U=\ker\Gamma\) is degree-\(<v\) evaluation on its nodes. For a plain receiver the Gale row can have both coefficients 1.

Put \(f=\delta+2,\ g=a-5\). Let \(F\) be the span of \(f\) disjoint group indicators on the distinguished labels. Give each group between 1 and \(v\) source labels, possible since \(f\le a-2\le v\) and \(fv\ge n\). For \(f=3\) specifically take counts \(v-1,v-1,1\). Put \(p,q\) in groups 1,2 respectively. Use \(b-f\) additional annihilator pairs in row \(e_0\), \(g\) ordinary and one mixed graph row with \(b-1\) eigenpairs each, plus one fixing pair in the mixed row, as in ABOVE_CENTER. Explicitly the eigenpairs are
\((e_l+\theta(e_0+e_2),z_\theta)\) with \(M_l z_\theta=\theta z_\theta\) on \(\ker\beta\), \(M_l:B\to\ker\beta\); the fixing pair is \((e_l+e_0+e_2,(I-M_l)^{-1}g_0)\), \(\beta(g_0)=1\). The count is \(b+(b-f)+(g+1)(b-1)+1=r\). The common radial annihilator \(W\) has free coordinates \(R\in F,\ Q_1,Q_2\in B^*,\ c_l\) for the ordinary rows. Row 3 is determined by the distinguished radial equations. With \(P=R+Q_2\), ordinary rows are \(-P M_l+c_l\beta\), and the mixed row is \(-P M_l-P(g_0)\beta\).

The normal subspace \(K_i\subset W\) at a distinguished pair has \(R(y_i)=0\), own \(Q\)-column zero, and vertical equations \(Q_{1j}+(w_i+w_j)Q_{2j}=0\) on the other columns. The mixed test is \(P(V_i)=0\), \(V_i=g_0+M_{\rm mix} y_i\); ordinary scalars are \(c_l=P(M_l y_i)\). Each graph multiplier can be prescribed freely on entries off its own column, with the own entry adjusting its \(\beta\)-value to 1 or 0, since \(P(y_i)=0\). The mixed test is independent generically as some outside multiplier is nonzero, giving \(\dim K_i=b-1+f-2=d\). Distinct selected labels use independent multipliers because their second marks are distinct basis elements. Variations of the actual graph parameters intersect the open of simple spectra on \(\ker\beta\) and invertibility of the mixed \(I-M_{\rm mix}\); the mixed fixing point need not be prescribed. As always, we first witness open rank conditions for free multipliers and then intersect these spectral opens.

## 2. Source kernel and generic estimates

A source kernel tuple requires all free coordinates to lie in the right code. For each group \(j\), the \(R_j\) polynomial of degree \(<v\) vanishes at its owned nodes. Their total free dimension is \(fv-n=\delta v+1\). Comparing degrees in the vertical equations as in the two-block scalar proof gives
\[
 Q_{2j}(z)=z^{v-1}S_j,\qquad Q_{1j}(z)=-(1+w_jz^{v-1})S_j
\]
at column \(j\), with \(S_j=0\) for source labels and arbitrary scalar on the \(b-n\) outside labels. We distinguish indices of groups from individual columns by writing \(G(j)\) for the group of column \(j\). Write
\[
           P_j(z)=R_{G(j)}(z)+z^{v-1}S_j .
\]
This list represents the candidate injectively: each group has an owned column on which \(S_j=0\). There are \(N_0=fv-n+b-n\) candidate variables. The graph has \(N_1=n+gh\) tests: pointwise mixed and ordinary modulo \(U\). Then \(N_0-N_1=s\).

For a nonzero candidate let \(Z\) be the common zero set of its list on source nodes, \(z_0=|Z|\le v-1\). The graph tests cost \(n-z_0+gh=N_1-z_0\) independent conditions: at each nonzero node a nonzero entry is available away from the own column, and the ordinary supported outputs have full rank modulo \(U\) by Vandermonde. If \(z_0\ge1\), all \(S_j\) are uniquely determined by the group polynomials at one such node and all columns of a group agree as polynomials. Hence the candidate dimension is at most
\[
           \min(\delta v+1,f(v-z_0)).
\]
Put \(x=v-z_0\). If \(x\ge a-2\), then
\(N_1-z_0-(\delta v+1)=(\alpha-3)v+x-(a-3)>0\).
If \(x\le a-3\), then \(N_1-z_0=(a-4)(v-1)+x>fx\) using
\((f-1)x\le(a-3)^2<a(a-4)\) for \(a\ge5\).
Thus no such candidate survives generically. For \(z_0=0\), the projective incidence overhead is exactly \(s-1\), so the generic kernel has dimension \(s\), with the matching lower bound from the block dimensions. If \(s=0\) it is injective.

For any designated subset of \(m\) of the two outside scalars \(S_p,S_q\), the additional requirement that those scalars vanish costs \(m\) independent linear conditions on candidates before imposing graph constraints. Thus the generic solution subset with those zeros has affine dimension at most \(\max(0,s-m)\). For the exceptional \(f=3\) support the polynomial \(R_3\) ranges in a space of dimension \(v-1\), so the condition \(R_3\in\langle1,z^{v-1}\rangle\) costs at least \(v-3>s-1\), as \(s\le a-3\) and \(v\ge a+1\). Hence every nonzero generic solution then has \(R_3\) independent modulo these two polynomials.

## 3. Exact geometry of the plain receiver

Each of \(K_p,K_q\) projects onto all its permitted vertical lines: for each, the mixed equation on \(R\) can be solved together with its own zero for fixed \(Q\) because the functionals \(R\mapsto R(y_i),R\mapsto R(V_i)\) are independent. We choose these mixed parameters to have that property. The two vertical lines at each column outside \(p,q\) are transverse by \(w_p\ne w_q\). At column \(p\) only \(K_q\) can contribute, with the opposite convention at \(q\). Therefore the vertical image of \(K_p+K_q\) misses exactly two dimensions, and cancellation of the \(Q\)'s forces each to vanish separately.

At \(Q=0\), the allowed \(R\) subspaces are
\[
      D_i=\{R\in F:R(y_i)=R(V_i)=0\},\qquad i=p,q.
\]
For \(f\ge4\) choose the induced \(V_p,V_q\) evaluations on \(F\) as group coordinates 3 and 4, respectively, so \(D_p+D_q=F\), \(\dim(D_p\cap D_q)=f-4\). For \(f=3\) take both evaluations the group coordinate 3; then \(D_p+D_q=\{R_3=0\}\), \(D_p\cap D_q=0\). All have \(\beta\)-value 1, as required. At \(Q=0\) and cancelling \(R\)'s, the difference in ordinary scalars is the map
\[
       R\in D_p\cap D_q\longmapsto
           (R(M_l y_p-M_l y_q))_{l=1}^g .
\]
It can be made injective: the difference vectors are arbitrary in \(\ker\beta\), whose pairing with \(D_p\cap D_q\) is full because that subspace does not contain \(\beta\). Also \(g\ge(f-4)_+\). Thus \(K_p\cap K_q=0\). Their quotient in \(W\) has dimension \(\alpha\) and its pure ordinary image has dimension
\[
    H=g-(f-4)_+=
      \begin{cases}\alpha-2,& f\ge4,\\ \alpha-3,& f=3.\end{cases}
\]
Modulo the pure ordinary image there are exactly the two missing vertical coordinates and, only for \(f=3\), the additional \(R_3\) coordinate up to fixed combinations of \(Q\)-entries. This last assertion follows by eliminating the vertical projection first and then using \(D_p+D_q\); all maps involved are linear.

## 4. Rank stratification of cross transfer

For a fixed nonzero source tuple \(H_i\), cross coefficients on its labels in a receiver row give the span of its entries in \(W/(K_p+K_q)\). Let \(m\) count the vanishing scalars among \(S_p,S_q\). The missing vertical coordinates on these entries are the evaluations of
\[
       S_p(-1+w_q z^{v-1}),\qquad S_q(-1+w_p z^{v-1}),
\]
independent whenever both are nonzero. For \(f=3\) we additionally obtain the independent \(R_3\) polynomial modulo the two powers by §2. Thus the entry span projects onto a subspace of dimension at least \(\alpha-H-m\) modulo the pure ordinary image.

To see the full \(H\) pure directions as well, condition on the source candidate with no common zeros and on the graph tests. The \(g\) ordinary scalar lists are independently arbitrary in \(U\), since the unconstrained graph outputs range over the entire list space before code membership. All non-ordinary coordinates of the tuple lie in the span of \(1,z^{v-1}\) and its \(f\) group polynomials. Kill that span by taking linear combinations of the entries on source labels. At least \(v-f-2\) coefficient directions remain, producing a freely variable matrix to the \(H\)-dimensional pure ordinary image, as the receiver multipliers are independent of the source multipliers. If this matrix has rank \(H-l\), its codimension is at least
\[
           l\,(v-f-2-H+l)\ge l,
\]
because \(f+2+H\le a+1\le v\). This includes \(H=0\) with only \(l=0\). One may use finitely many rank charts for the span being killed. The total transfer rank is therefore at least \(\alpha-m-l\), on incidence strata of projective overhead at most \(s-m-l-1\) by §2 and the independent conditioned lift cost. In particular at the generic pair of blocks, for each \(j\in[0,\alpha]\) the cone of lower kernel vectors giving rank at most \(j\) has dimension at most
\[
              \max(0,s-(\alpha-j))\le s j/\alpha .
\]
These upper bounds on the dimensions of projective rank strata are open conditions on the charts with exact block ranks, by upper semicontinuity of fiber dimension for projective morphisms. They therefore survive the release of special receiver parameters and intersection with the spectral opens. The actual factors obtained witness these rank bounds on the unrestricted irreducible common factor and diagonal Gale parameter space. The same holds simultaneously for all prescribed source-receiver pairs by intersecting finitely many such nonempty opens.

## 5. Global rank-strata incidence

When \(s>0\), for a nonzero tuple of all \(T\) source kernel vectors stratify by their ranks \(j_{ik}\) at every receiver \(k\), using zero ranks for zero components. The dimension \(D_i\) of the cone of possible \(i\)-th vectors on a fixed stratum satisfies \(D_i\le s j_{ik}/\alpha\) for every \(k\). For fixed vectors the independent cross-coefficients in receiver \(k\) therefore give output rank at least
\[
          \max_i j_{ik}\ge \frac{\alpha}{sT}\sum_i D_i .
\]
Summing over \(J\) receivers gives at least \(\sum_i D_i\) conditions because \(\alpha J\ge sT\). But the projectivized source tuple has dimension at most \(\sum_i D_i-1\). Thus no nonzero tuple survives generic cross-coefficients. When \(s=0\) or \(T=0\) no transfer is required. The plain receivers are injective and the resulting Gale matrix has full row rank by its diagonal blocks. Hence the actual normal array has zero kernel, the ordinary tangent sum is full, and the standard nonzero minor interpolation gives the integer-grid witness.
