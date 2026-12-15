# RECT-H3 G40 — Recovery of every excluded ordinary group in the mixed two-plane graph

2026-12-15 JST. This is an arbitrary-dimension strengthening of G39A, plus an explicit negative-budget infinite family. It is not a proof of all H3.

## 0. Data and dependency

Let A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1), and R=ceil(ABC/(L+C))=sm+q with 1<=q<s. Either of the first two non-largest factors can play A. Split A into s two-planes, with M_h=m or m+1 labels, q high groups, K_h=2B-M_h and D_h=M_h-B=B-K_h. G38 §4 gives D_h>=0, K_h>=2 and M_h<C. Inherit G39's genuine graph: each h has any full receivers F_h and at most one partial receiver p(h), distinct from h and F_h. Use f_h=sum_{g in F_h}(K_g-2)<=D_h, d_h=D_h-f_h. Use G39 §1.1–1.2 for the exact full-elimination and single-partial-donor rank. We do NOT assume G39's excluded-ordinary gate, or use the conclusions of its arithmetic specializations.

## 1. Generic pencil kernels supply genuine ordinary pairs after fixing a quotient

Work over C. Let V=C^B, Q_f=C^J (J<B), Q_g=C^K (2<=K<=B). The two pairs of quotient maps P_{f,1},P_{f,2}:V->Q_f and P_{g,1},P_{g,2}:V->Q_g are independently generic. In the group f, each label has finite first slope t, and its middle vector lies in

    U_f(t)=ker(P_{f,1}+t P_{f,2}).

Let d=B-J>0 and n=ceil(B/d). Suppose

    2B-n > 2(K-2).                                      (1)

Then, for generic fixed quotient pairs, for every two-dimensional linear subspace W of Q_g^*, there are a finite slope t and y in U_f(t) for which the two evaluations P_{g,1}(y), P_{g,2}(y) on W are independent. For every line W there is a nonzero evaluation. These conclusions hold on nonempty opens in the slope/vector parameter space for each fixed W, not merely for generic W.

### 1.1. Independent subspaces from one pencil

Write B=ud+v with 0<=v<d. Take u distinct finite scalars t_1,...,t_u, and t_{u+1} if v>0. There exists a pencil with full rank at every finite t, whose kernels at t_1,...,t_u have dimension d and are mutually independent, and which has an additional v-dimensional subspace in the last kernel independent of all previous ones. To see this, split V into d blocks, v of size u+1 and d-v of size u. On a block of length e use the e-1 equations y_{j+1}-t y_j=0 (j=0,...,e-2). Its kernel is the vector (1,t,...,t^(e-1)). Vandermonde independence gives u independent kernel vectors on every block and one further vector on each of the v longer blocks. The total number is B. The number of equations is B-d=J. Hence the specified direct-sum kernel/subspace condition holds on a nonempty open of the space of pencils, by the rank minors (at the fixed t_i). For a generic f pencil fix such subspaces V_i, with sizes d_i=d for u pieces and v for the last if v>0. Their direct sum is V and sum d_i=B, with n nonempty pieces. This argument uses only independent linear algebra at fixed distinct slopes, not a generic-pencils classification theorem.

### 1.2. Dimension argument simultaneous over all W

For a fixed W of dimension 2, restriction of the target pair to V_i and evaluation on W gives an arbitrary pair of maps A_i,B_i:V_i->W^*. These restrictions are independent across i because V=direct sum V_i and Q_g->W^* is onto. The pair is bad when A_i(y),B_i(y) are dependent for every y in V_i. The bad locus has dimension <=2d_i+1 in the 4d_i-dimensional space of pairs:

* If one map has rank two, pointwise dependence forces the other to be a scalar multiple. Proof: choose two vectors with independent images; their sum forces the scalar multiples to agree. Adding a vector in the kernel forces its other image to be zero. Every remaining vector is handled against an independent image.
* If both maps have rank at most one, either the ranges lie in a common line, or both are nonzero with different ranges and some y lies outside both kernels, contradicting pointwise dependence. The proportional case includes a zero map. The common-line case has at most 1+2d_i parameters (choose the line and each scalar functional). The proportional case has the same bound (choose one arbitrary map and a ratio, including the case one is zero).

Thus the bad-pair codimension is >=2d_i-1. The simultaneous bad locus for fixed W has codimension at least sum_i(2d_i-1)=2B-n in the target-pair parameter space. Incidence over Gr(2,Q_g^*) of dimension 2(K-2) still has dimension strictly less than the target-pair space by (1). Its image is contained in a proper closed subset (one may also use projectivity of the Grassmannian). Choose the target pair outside this subset. Then no W is bad simultaneously on all V_i. Since V_i is contained in U_f(t_i), the desired independence occurs at some t_i and y in V_i. Once it occurs, it persists on a nonempty open of the family of slopes and vectors. If a line annihilated every ordinary pair, adjoining an independent vector would give a two-dimensional W bad at every t, a contradiction. This proves §1.

For comparison, the simpler sufficient condition d>=K-1 follows from the generic pencil restricted to one fixed U_f(t): every projective combination has corank at most one and the combined two maps are onto. The all-W incidence proof above works even if no single fixed slope has this property.

### 1.3. Actual rank-one ownership while varying labels

For generic fixed P_f the solution family (t,y) with y in U_f(t), over the open finite slopes where the pencil has full row rank, is a vector bundle of rank d over an affine open. Its M_f-fold product, with distinct slopes, is irreducible. On it the condition that the M_f vectors (1,t_i) tensor y_i span the kernel of the combined quotient map is open and nonempty: this is the quotient realizability of EVEN_FOUR §1 / G38 §1.2, for M_f>B. Equivalently the generic quotient is realizable by exactly these rank-one labels; a generic finite-slope selection can be used by the invariant projective first-factor change of basis and quotient genericity. The middle vectors span V on the same nonempty open; this follows from the same realization, or from the fact that the kernels collectively span V by §1.1 and M_f>=B. A product of irreducible label families permits each label to be chosen independently generically and the choice to be intersected with this ownership open. The third vectors of f do not enter its quotient and are also free. Therefore the ordinary two rows furnished by label (t,y,z) are actual A-arm rows. Fixing the quotient does not turn them into invented independent rows. Full-recipient quotient maps can always be pinned to generic values simultaneously with the nonempty-open rank tests in G39: their realizable parameter map is dominant onto the generic quotient-pair chart (up to a freely chosen quotient basis), and the fibers above this chart are these generic rank-one label families. For groups used only as fixed recipient quotients in the donor rank tests, the tests depend on P_f, not on any particular realization of its labels.

### 1.4. Conditional ordinary rank steps

Having fixed quotient data and any other donors' rows, let H be a residual vector space of target maps from the remaining third space to Q_g^* (equivalently use the transposed convention for Q_g). If some evaluation image H(z) has dimension >=2, select W of dimension 2 within it. By §1 a label of f can be chosen to have two independent ordinary evaluations on W, hence these actual rows lower dim H by two. The same statement holds for freely generic ordinary groups. If dim H=1, choose a nonzero evaluation and remove it with one row. If every evaluation image is at most a line and dim H>=2, the common-line lemma of G38 §1.3 applies; later surviving maps have rank <=1. As in G39, a generic ordinary rank-one exclusion will handle that event. The ordinary steps can be iterated with the same fixed quotient because different labels' allowed slope/vector families are independent; no change of the pinned quotient is made, and the ownership and distinct-slope opens persist by irreducibility. For a fixed parameter choice of the donors and generic quotients, the ordinary success obtained by these steps is a nonempty open (ranks are minors).

## 2. G40A: all excluded ordinary groups are recoverable for B>=5

For a target g, retain G39's S_g={h:g in F_h}, T_g={h:p(h)=g}, and former excluded set

    Z_g=(union_{h in T_g} F_h) \ ({g} union S_g union T_g).

For every f in Z_g, some h has a full edge h->f, whence

    B-D_f-2=K_f-2<=D_h<=D_f+1.

In particular B<=2D_f+3, and B>=5 forces D_f>=1. Put d=D_f and K=K_g in (1). Since counts differ by at most 1, D_g>=d-1. If d>=2,

    ceil(B/d)<=2+ceil(3/d)<=4 < 2D_g+4.

If d=1, then B<=5. Since B>=5, B=5; a full edge requires D_h>=B-d-2=2, so all counts have D>=1, including D_g. Thus ceil(B/d)=5<2D_g+4. In both cases the inequality is exactly (1), as K_g=B-D_g. Consequently EVERY former excluded group can now supply ordinary pairs. No extra numerical recovery gate is needed in this two-count graph. (The B=4 case is not asserted here; four-row H3 has a separate recorded proof.)

**The new global sufficient condition** is exactly G39A except that the free ordinary label count is now

    N_g=R-M_g-sum_{h in S_g union T_g} M_h.              (2)

There is no Z_g penalty. Explicitly let l_g=C-M_g-sum_{h in S_g}M_h, d(g,h)=min(d_h+2,K_g). If l_g<=0 the target is finished. Otherwise choose at most one main donor j in T_g. For each other partial donor h choose integer lambda_h>=0 with K_g lambda_h<=M_h*d(g,h) and sum lambda_h<=l_g. Let l'=l_g-sum lambda_h. If l'=0 the target is finished. Otherwise require K_g l'<=2N_g if there is no main; or M_j*d(g,j)+2N_g>=K_g l' if there is one. If M_j*d(g,j)<K_g l' also require M_j+N_g-l'>=floor((K_g-1)/2). All source f_h<=D_h and these target gates imply H3.

Proof: run G39 §1.1–1.3 up to and including all full incoming span elimination, disjoint chunks and main donor rank. These steps depend on the source first/middle/third variables and target and full-recipient quotient maps, not the individual rank-one realizations of a quotient-only group f in Z_g. They are simultaneous nonempty opens in the common parameter space, as proved there. Fix generic quotient data used by these tests and actual source variables where the rank tests hold; all quotient-only groups in Z_g remain free in their own slope/vector families, third factors included. The other free ordinary groups remain entirely free as before. The fixed data can be chosen to satisfy the finitely many generic pencil-pair properties in §1 for the recovered groups, since the quotient map is dominant and the G39 rank tests hold on nonempty opens. Apply §1.4 and the ordinary dimension argument to the full N_g in (2). For the common-line case, the same rank-one exclusion as G39 uses any ceil(K_g/2) ordinary pairs among the main and all free ordinary labels (no chunk labels). In the unrestricted genuine label parameter space these pairs generically span Q_g: the selected middle vectors are independent as their number is <=B, and P_g is independently variable; more explicitly the ordinary rows may be assigned to independent coordinate covectors up to K_g using the two maps on those independent vectors. The complement third vectors are in general linear position, because main/free third variables are unrestricted there. These conditions are nonempty opens in the same parameter family with the fixed graph and the chosen chunk specialization. In more detail, fix the main-donor parameters generically so that every subset of its ordinary pairs spans min(2j,K_g) for j selected labels up to ceil(K_g/2); this minor condition is nonempty in the unrestricted source/quotient parameters since the selected middle vectors can be independent, and hence intersects the donor rank opens. Add each selected free/recovered label to that span: on the annihilator W of its current span, §1 (or the ordinary free pencil lemma) adds two independent rows when dim W>=2, and one when dim W=1. This proves the subset-spanning condition even conditional on the fixed quotient and main donor. There are finitely many subsets, so their opens can all be imposed in the product of the label families. Third-vector general position is another independent open. No conditional independence of a main source's own normalized derivative rows is assumed. The ordinary-step full-rank condition in the branch where no common-line event occurs can be stated as a sequence of minors, and if an event occurs the line exclusion forces zero at the end. More formally, take generic quotient and donor data; independent generic choices of each remaining label lower dimension by two whenever the preceding residual evaluation has rank >=2, otherwise give the common-line alternative. Simultaneously impose the rank-one exclusion open, possible by the genericity of all unrestricted middle and first factors (including the realizations above). Thus either the dimension bound or the line exclusion finishes the target. Intersect the target rank opens in the unrestricted actual parameter space and use the same two-stage lifting and integer maximal-minor grid bridge as G39. This proves the sufficient condition for arbitrary dimensions in its stated setting.

For completeness the grid bridge is the nonzero ABC-by-ABC minor of the literal tangent matrix: its entries are degree-two polynomials with integer coefficients in the factor coordinates, so total degree is at most 2ABC. A nonzero polynomial with degree at most 2ABC in each variable is nonzero on some point of {0,...,2ABC} in every variable, by repeated univariate interpolation. This is precisely a grid of size 2ABC+1 in the official bounded-witness formulation.

This removes the entire excluded-ordinary obstacle, not the fractional-chunk rounding or the at-most-one-partial-receiver obstacle.

## 3. G40B: a new explicit unbounded negative family relative to uniform windows

For every integer n>=6, take sorted

    (a,b,c)=(8,2n,6n+19),  (A,B,C)=(a,b,c),  s=4.

Then L=2n+6, C=3L+1. It is strict: C>L and (A-1)(B-1)-C=8n-26>0. With m=3n, delta=2BC-m(L+C)=n, and 0<4n/(L+C)=4n/(8n+25)<1. Hence R=4m+1=12n+1. Write x_g in {0,1} with exactly one 1, indices modulo 4, M_g=3n+x_g,K_g=n-x_g,D_g=n+x_g. Set

    F_h={h-1},   p(h)=h+1.

The source budget is d_h=2+x_h+x_(h-1)>=0. At target g the full incoming donor is h=g+1, partial incoming j=g-1, and the sole remaining ordinary group is g+2. It was excluded under G39 because F_j={g+2}. Now it is fully available. Exact numbers:

    l_g=19-x_g-x_(g+1),
    N_g=3n+x_(g+2),
    d(g,j)=4+x_(g-1)+x_(g+2).

The last expression is not clipped for n>=6. For g high, capacity is (3n)*4+2(3n)=18n >=(n-1)*18. If g low and the high is g+1, the capacity is 18n=K_g l_g. If high is g-1, capacity is (3n+1)*5+2(3n)>=19n. If high is g+2, capacity is 3n*5+2(3n+1)>=19n. Line gate follows from R-C=6n-18>=floor((n-1)/2). All G40A conditions are proved. The integer-grid witness follows from the same rank argument.

Here E=AB-R=4n-1, L<E<f(2)=4n+10; hence canonical t=1 is negative. Both n and delta=n grow without bound. This assignment fails G39A with Z (e.g. a low target with high g+1 has only 12n partial rows to fill 18n entries). It is also outside every uniform cyclic window of G39B in this split: w>=2 is impossible for a low source because even the two cheapest full costs (n-3)+(n-2)>n for n>=6. With w=1 put the sole high at g+1, leaving target g, its full-incoming g-1 and partial g-2 low. The partial capacity plus clean ordinary supply is 18n+2<19n. With w=0 even a fully clipped donor leaves at least 18 third dimensions after subtracting the two owner counts; its target K_g=n can be chosen low, and the two remaining ordinary groups supply at most 12n+2<18n. Thus w=0 fails too. This is a strict extension of that architecture, not a claim of disjointness from every other theorem in the shared ledger.

## 4. Scope

The graph still permits only one partial receiver per source; all general mixed-format arithmetic feasibility, disjoint chunk rounding, odd/odd axes and noncontainment Gale outside separate known theorems remain open. The generic incidence proof is characteristic zero and the finite-field tests are only regressions. No Lean verification or upstream acceptance claimed.
