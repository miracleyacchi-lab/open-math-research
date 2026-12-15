# RECT-H3: full-spark critical conormal lines and simultaneous ghost completion

2026-12-15 JST. Paper-level continuation of the local row-Gale and uneven-grid research. We prove a direct no-tensor-grid result for every pair of radial dimensions at defect one, extend it to mixed counts, then use it to identify exactly the remaining higher-defect compatibility. This is not unrestricted H3. No Lean validation, upstream submission, or novelty claim over the whole archive.

## 1. Radial conormal lines at critical count

Over C let A,B have dimensions a,b with 4<=a<=b, P=(a-1)(b-1), K=ab-P=a+b-1. Take P actual pairs (x_i,y_i) in A x B. Let W be the space of bilinear forms F on A x B satisfying F(x_i,y_i)=0 for every i. Generically dim W=K, because generic decomposable evaluations are independent up to ab (coordinate-product specialization). Put

    L_i={F in W: F(x_i,-)=0 and F(-,y_i)=0}.

Generically dim L_i=1: quotient both factors by the corresponding lines, dimension P; the remaining P-1 actual freely generic projected scalar pair evaluations are independent. The common factor space is irreducible; the finitely many dimension conditions hold simultaneously. Note P>=K for a,b>=4.

**Theorem 1.** Generically the P actual lines L_i span W, and ANY subset of <=K of them is linearly independent. There are no dimension ratio or divisibility conditions.

We prove the spanning claim by a structured radial-pair specialization followed, only in square a=b, by transfer of one actual y factor across two columns. This is not a supported grid of original tensor owners.

## 2. Column specialization and its true conormal lines

Index the P pairs by (i,j), 1<=i<=a-1, 1<=j<=r=b-1. In the B factor take e_1,...,e_r,e_b and
    y_ij=e_j+beta_ij e_b.
In A take generic hyperplane H_j=ker lambda_j with basis x_1j,...,x_(a-1)j and complement vector x0_j normalized by lambda_j(x0_j)=1. Require beta_ij distinct within column j, and lambda_k(x_ij) nonzero for k!=j. These hold on nonempty elementary parameter opens; the witnesses below realize them. Let T_j:A->H_j send x_ij to beta_ij x_ij and x0_j to 0. Specify F by last column u=F(-,e_b) in A* and free scalars v_j=F(x0_j,e_j). All radial equations then give uniquely
    F(-,e_j)=-u T_j+v_j lambda_j.
Indeed evaluating at basis x_ij and x0_j gives precisely these equalities. Thus W is identified with A* direct sum C^r, with dim K exactly.

For the owner (i,j), its C-column condition F(-,y_ij)=0 forces u(x_lj)=0 for l!=i by distinct beta, and the own row condition forces u(x_ij)=0. Thus u is a multiple of lambda_j. If u=lambda_j, the conormal line has unique generator
    ell_ij=(lambda_j, v^(ij)),
    v_j^(ij)=-beta_ij,
    v_k^(ij)=lambda_j(T_k x_ij)/lambda_k(x_ij)   for k!=j.       (1)
All its remaining row conditions follow by these formulas. A solution with u=0 has all v_k=0 (including at j), so the line is indeed one dimensional. The differences of two generators in one column lie in the pure v-space V=C^r.

### A simultaneous exact witness for spanning V

Represent the first three coordinates of A as coefficients of polynomials of degree <=2 in an auxiliary variable X, and let E be the remaining a-3 dimensional complement (a>=4). Choose distinct t_j with no difference equal to +1 or -1 (e.g. t_j=3j). Use lambda_j evaluation at X=t_j annihilating E, and
    x0_j=1,
    x1_j=(X-t_j)^2,
    x2_j=X-t_j,
    x3_j=(X-t_j)^2+(X-t_j)+E_1.
For a>4 complete H_j by x_ij=(X-t_j)+E_(i-2) for i=4,...,a-1, with E_l the chosen basis of E. These form a basis and all cross evaluations are nonzero. Define Delta_j=ell_1j-ell_2j, Delta'_j=ell_3j-ell_2j, identified with v-space vectors, and delta_k=beta_1k-beta_2k, delta'_k=beta_3k-beta_2k.

Put d=t_k-t_j. In the kth basis,
    x1_j=x1_k+2d*x2_k+d^2*x0_k,
    x2_j=x2_k+d*x0_k,
    x3_j=x3_k+2d*x2_k+(d^2+d)*x0_k.
Using (1) gives exactly
    (Delta_j)_k=delta_k (k!=j), =-delta_k (k=j);
    (Delta'_j)_k=delta'_k*(d-1)/(d+1) (k!=j), =-delta'_k (k=j). (2)
For example in the first formula v_k^(1j)=beta_1k-2 beta_2k and v_k^(2j)=-beta_2k. The second formula follows since lambda_j(x3_k)=d^2-d.

The r rows Delta_j form matrix (ones_{r x r}-2 I) diag(delta_k), nonsingular since r>=3 and all delta_k!=0. Thus V is spanned by differences.

We need a stronger fact for the square perturbation: for any fixed excluded column j*, V is spanned using only differences from the other columns. Indeed the r-1 rows Delta_j (j!=j*) are independent. Choose j0!=j*. In (2) take delta'_k=0 except delta'_(j0)!=0. Then Delta'_(j0) is a nonzero multiple of coordinate vector e_(j0); this vector is not in the span of the r-1 rows. To see this divide columns by delta_k: if a row combination were a nonzero multiple of e_(j0), its coordinate at j* would be sum of the row coefficients=0, and each coordinate j!=j* would then be -2 times its own coefficient, forcing their sum nonzero. Contradiction. This determinant witness was computed using formal beta values where some beta_3k-beta_2k=0; formulas (2) are polynomial there. Their determinant is a nonzero polynomial, so choose sufficiently generic beta distinct within EVERY column to retain rank. No claim that owner kernels at the coincident-beta specialization itself are lines is needed. The finite nonempty open conditions for every exclusion meet.

All of these difference-rank properties persist for generic lambda_j, bases of H_j, x0_j and beta. The parameter space is irreducible: parameterize each basis and complement by an invertible a x a matrix, take lambda_j dual of its complement vector, and take independent beta. All formulas rational on the nonempty cross-evaluation chart. In particular we may impose at the same time rank(lambda_1,...,lambda_r)=min(a,r).

## 3. Rectangular and square radial dimensions

If b>a, r>=a, so the lambda_j span A*. From Section 2, V lies in the span of lines, and projection to A* is onto. Hence the span equals W.

If b=a, r=a-1, then at the generic column specialization the span is precisely the hyperplane with u(v)=0, where v is any nonzero vector spanning the common kernel of all lambda_j (which are independent). We now prove the missing one dimension by an actual perturbation. Fix a column j and a different column k. Write
    v=sum_l c_l x_lj;
generically c_1!=0. Tilt ONLY y_1j to
    y_1j(eps)=e_j+beta_1j e_b+eps e_k.
All x factors and all other y factors remain fixed. The radial equations still identify W(eps) rationally (indeed regularly on this chart) with A* direct sum C^r via u and v_j, since all other columns are solved first and the equations in column j are solved in its fixed A basis. Every L_i(eps) remains a line near eps=0: dimension is at least one by the P-1 quotient count and the rank at eps=0 is already maximal. Normalize its generator so the coordinate u(x0_l)=1 for its original column l, possible in a neighborhood of zero. Thus all generators are rational and regular at zero.

For each owner in any column l!=j, the unaltered own row/column equations in that column still force u in C lambda_l. Hence its u(v) stays zero IDENTICALLY under the tilt. For an unaltered owner i>=2 in column j, F(-,e_j)=-beta_ij u. Its own row annihilation and all the other unaltered pairs of column j force u(x_lj)=0 for l!=1 (including l=i). The sole tilted radial equation reads
    (beta_1j-beta_ij) u(x_1j)+eps F(x_1j,e_k)=0.
Therefore for generator ell_ij(eps), derivative at zero is
    (d/deps) u(v)|_0 = -c_1 F_ij^0(x_1j,e_k)/(beta_1j-beta_ij). (3)
Here F_ij^0 denotes actual bilinear form (1).

For i=2 the numerator is generically nonzero: let
    zeta=x_1j-[lambda_k(x_1j)/lambda_k(x_2j)] x_2j.
This is a nonzero vector in H_k, and F_2j^0(x_2j,e_k)=0, so the numerator equals -lambda_j(T_k zeta). Since restriction of lambda_j to H_k is nonzero, there is an endomorphism of H_k taking zeta outside its kernel. Endomorphisms with simple spectrum and the cross-evaluation conditions on their eigenbasis form nonempty opens; thus varying T_k by its genuine eigenbasis and eigenvalues gives the nonzero condition generically. This condition meets the other difference-rank opens. The numerators for i=2,3 are independent of beta in column j because the formula for other columns (1) depends on lambda_j, x_ij and T_k only. Therefore the two expressions (3) for i=2 and i=3 are generically distinct as beta_2j, beta_3j vary independently with beta_1j fixed. The requirement c_1!=0 is likewise a nonempty open in the basis of H_j.

At eps=0, ell_2j-ell_3j is in V, which is spanned by differences drawn ONLY from columns other than j by Section 2. Express it as a constant linear combination of those differences. Subtract the same combination from ell_2j(eps)-ell_3j(eps), yielding a vector identically zero at eps=0, whose u(v) derivative is nonzero by (3). Divide by eps. At zero the limit of this span vector lies outside the original K-1-dimensional hyperplane. Along with K-1 independent original vectors varying regularly, it gives a nonzero determinant limit. At sufficiently generic finite nonzero eps all K independent vectors belong to the span of ACTUAL conormal lines. This proves full span W also for a=b.

These constructions prove a nonempty rank-open condition on the irreducible space of P radial pairs. Permutation symmetry now proves that EVERY subset of K lines is independent generically: one subset has a nonzero minor; relabeling makes the analogous open nonempty for each subset; their finite intersection is nonempty. Smaller subsets extend to K. This proves Theorem 1. No independent abstract Grassmannian line assumption.

## 4. Entire original H3 band with n >= (a-1)(b-1)

Let 4<=a<=b<c<(a-1)(b-1), L=a+b-2, P=(a-1)(b-1) and n=ceil(abc/(L+c)). Since c<ab-L, n>c. The actual dual annihilator of n tangent spaces is determined by a linear map F:C->W, where W annihilates the n genuine pair evaluations (x_i,y_i). For each i, require F(z_i) in the actual L_i of its pair. Dominant generic z_i span C. If n>=P+1, every L_i=0 by the quotient rank computation, so F=0 (the familiar vanishing case). At n=P, K=ab-n=L+1, each L_i is a line and Theorem 1 applies.

Let e=n-c and let G be an e x n full-row-rank matrix of relations between z_i, with columns g_i. Evaluation tuples w_i=F(z_i) descend to C if and only if
    sum_i g_i tensor w_i=0.
Conversely any such relation matrix is realized by choosing a quotient C^n/rowspace(G) identified with C. To make the columns g_i tensor L_i independent, distribute the n labels into e groups of size <=K, taking each group's coefficient vectors to be the corresponding coordinate vector of C^e. This is possible precisely when n<=e K, and groups can be nonempty since e<=n. Every group is independent by Theorem 1; all groups lie in distinct coefficient rows. Thus this true relation matrix has zero conormal kernel. The inequality is automatic:
    eK-n = n(a+b+c-2)-abc >=0.
Hence actual tangent span onto for every strict H3 format with n>=P, including all n=P, no restrictions on a,b ratio, parity, or slack. A nonzero abc-row actual Jacobian minor has degree <=2abc in factor coordinates, so nonzero somewhere on the product grid {0,...,2abc} by successive univariate root bounds. This proves the exact bounded integer quantifier version there. More explicitly the nontrivial n=P region is exactly
    (P-1)(a+b-2)/(a+b) < c <= P(a+b-2)/(a+b-1)
intersected with integer strict H3 inequalities. All c in the band, perfect and rounded, are covered directly; no original tensor grid, and no claim that other established methods do not cover parts or all of it.

## 5. Arbitrary mixed profiles at critical radial count

Use mixed dimensions (a,b,y) with a,b>=4 (swap if needed), P=(a-1)(b-1) genuine radial pairs (total C-only arms including owners), K=a+b-1. There are p owners among the P labels, q additional A-only probes, h additional B-only probes, total N=p+q+h row-labels in Y. A probe on the A direction restricts F(z_label) to forms vanishing at an external B direction (T=ker right evaluation, dim b-1); a B probe restricts to S=ker left evaluation, dim a-1. These are generic external directions, not tied to the radial pair labels. All p owners restrict to one-dimensional L_i. The usual exact mixed Gale identity applies.

For N<=y, independent row labels give exact conormal (y-N)K+p+q(b-1)+h(a-1). For N>y set e=N-y; suppose q<=e and h<=e. Then **exact generic conormal**
    [p+q(b-1)+h(a-1)-eK]_+                               (4)
holds for ALL such integer parameters. This matches the expected dimension count. Proof: generic T,S have the stated dimensions by quotient rank; T intersect S=0 since quotient by both external lines has dimension P and all P radial pairs project generically to independent scalar tests. Hence the bases in a row with one of each side type together occupy K-1 dimensions. For a row with neither, one, or both side types, the capacity for independent owner lines modulo the side span is respectively K, a, b, or 1. Indeed all P actual L_i span W, so their projections span the quotient. The external side directions are independent of the radial labels; invariance under permutation of radial labels proves any subset of size at most the quotient dimension projects independently, by the same finite-open argument as Theorem 1. This applies simultaneously to arbitrarily many slots (no bound on y) since a single slot has a rank witness on the common irreducible parameter space.

Choose e rows with at most one A side and one B side in each (possible by q,h<=e), maximizing their union if desired. Sum owner capacities is C=eK-q(b-1)-h(a-1), nonnegative. If p<=C distribute p owner lines among these slots within capacities (fill empty rows first, possible because N>e and the chosen union is min(e,q+h)); if p>C fill all capacities and put remaining labels arbitrarily. Using true coordinate-supported coefficient vectors and projected-line independence gives rank min(p+q(b-1)+h(a-1),eK); resulting rows of relations can be made full row rank by the nonempty generic open even if an initial unused row appears. This yields (4). The side-space dimensions and counting are literal, no generic-subspace replacement. This is an extension with no lower bound on a,b beyond 4, at delta=1 in prior mixed notation. In particular for original n=P it recovers Section 4.

## 6. Exact higher-defect reduction by simultaneous ghost completion

This result is useful for EVERY outstanding strict H3 format, but does not establish independent subspaces across ghost families. Let n<P, s=P-n>=1, e=n-c>0, K=a+b-1. Take n genuine radial pairs and s+1 independent extra radial pairs (ghosts, NOT added original tensor owners). W'=annihilator of the n originals, dim K+s, and W0=annihilator of all P+1 radial pairs, dim K-1. Each original owner space L'_i={F in W': both own rows/columns vanish} has generic dimension s+1. Define E:W'->C^{s+1} by ghost pair evaluations; E is onto. The restriction E|L'_i is bijective: after fixing L'_i, s+1 genuine freely generic rank-one evaluations span its dual by the elementary maximal-rank argument, and all finitely many labels meet on a common open. Thus let ell_ij be the unique form in L'_i with ghost evaluation j equal to 1 and every other ghost evaluation zero. These are actual generators of the lines of the completed P-label problem that retains all ghosts EXCEPT j. Theorem 1 now says for every j that its n actual original line generators are full spark in W_j=E^{-1}(C e_j) (dimension K), even though they are correlated across j. (If n<K, every subset is independent up to n.) All line/deletion opens hold on the common radial+ghost factor space by finite intersection of nonempty opens.

Let G have columns g_i as in original Gale. The original dimension budget reads
    e(K+s) >= n(s+1), equivalently e K>=n+s*c.
Hence n<=eK. For EACH family j, the n vectors g_i tensor ell_ij are independent for generic common G: partition labels into e groups size<=K just as above, or regard this as a nonempty open separately for each j and intersect them. Set V_j=span_i(g_i tensor ell_ij). It has dimension n, projects onto C^e tensor C e_j by I tensor E, and its kernel U_j=V_j intersect (C^e tensor W0) has dimension n-e=c. Explicitly
    U_j={sum_i t_i g_i tensor ell_ij : t in ker G}.
The entire conormal Gale map has domain direct sum of all (s+1)n line coordinates; its image is sum_j V_j. Projecting to the (s+1) coordinate directions of the common ghost evaluation yields independent coordinate images of total dim (s+1)e. Its kernel upon restriction to that image is exactly sum_j U_j: the independent ghost coordinates imply each summand contributing to a zero projection lies in its own U_j. Consequently the EXACT original generic conormal is
    (s+1)c - dim(sum_(j=1)^(s+1) U_j).                    (5)
This follows solely from actual rank identities and proves all individual family ranks simultaneously, with no assumptions about cross-family complementarity. It is an exact reformulation to (s+1) subspaces of dimension c in C^e tensor W0, and the dimension budget is precisely (s+1)c<=e(K-1). In particular the universally valid upper bound in this regime is s*c by taking just one U_j. To finish all H3 by this approach one must prove the U_j sum is DIRECT. That is not a consequence of Theorem 1 alone because shared ghost pairs and G introduce correlations. This is a concrete remaining geometric problem, not an assertion of a completed proof or a new equivalent problem whose full rank is assumed.

## 7. Sources and scope

Exact official H3: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (current page retrieved).
S. Friedland, https://arxiv.org/abs/0805.3777.
J. Draisma, A tropical approach to secant dimensions, doi:10.1016/j.jpaa.2007.05.022 (alternative tropical bound inspected, not used in the theorem).
Prior local h3_row_gale/PROOF.md Sections 1--4 (actual Gale identity and zero-owner regime), h3_uneven_rows/PROOF.md, and paired-completion/multi-slot archives (higher-defect gates). Targeted default-branch GitHub search in miracleyacchi-lab/open-math-research for critical-line phrases returned no hits, not evidence that a result is absent. We have not exhaustively reread every historical manuscript or established priority. This is paper-level mathematics with supplementary reproducible exact-modular controls, not Lean verification. No upstream submission.

## 8. High-defect unrestricted-width packets, using retained homogeneous growth

The earlier Library file `friedland_h3_near_boundary_PROOF.md` (libfile_fde3_f-22340d84a4a08191b9f672dca42ee7ef_d793ecd50af08191a0a41d7e23b43661) was retrieved and Section 3--7 read this turn. It already proves the near-boundary rank statement for 1<=delta<=min(a,b)-2 via earlier subset-sum and fixed seed minors. Thus Sections 1--4 of this paper give an independent purely symbolic line proof in a previously claimed sector, not an assertion of previously uncovered H3 formats. The following extension targets delta>=a-1, OUTSIDE that theorem. We explicitly reuse the paper-level prior inputs instead of repeating them. Their full historical/Lean validation is not claimed.

For strict H3 use radial dimensions a<=b, n required labels, e=n-c, E=ab-n, L=a+b-2, delta=E-L=P-n+1>0. Recall actual owner spaces dim delta. The local preceding archive friedland_h3_multi_slot_20261215/PROOF.md (Sections 1,2.2,2.3) proves homogeneous E-slot growth: at radial dimensions d0,z>=4 with delta<=d0-1 and r<=z-2, divisible capacity E0=d0+z-2+delta, give each of r rows E0/delta private owners and h<=r shared owners, total <=beta0=d0*z-E0. The actual kernel at d0 is h delta, by the retained subset-sum theorem for delta<=d0+z-4. Growing d by t and increasing beta by (z-1)t at fixed delta gives kernel exactly [h delta-r t]_+, with no h delta<=d0 constraint. This is a prior theorem, not independently reproved here; its proof uses independent scalar tests on a relation kernel, full column rank shared coefficient array, row permutation symmetry and a literal radial quotient pole.

**Theorem 2 (general pure packet criterion).** Let delta>=3, v=E mod delta, b0=b-v, E0=E-v, beta0=a*b0-E0. Suppose b0>=delta+1. For ANY integer 1<=r<=a-2 with
    floor(r E/delta)<=beta0,                              (6)
the actual pure Gale map into r coefficient rows has injective generic columns for every number m<=floor(r E/delta) of participating owner labels (at the FINAL radial dimensions, all n radial labels retained). In particular if e is split into r-row packets, plus one tail of width t<r, and
    n <= floor(e/r)*floor(r E/delta)+floor(t E/delta),      (7)
the original H3 statement holds. There is no upper bound on e or n. If the primitive width r=delta/gcd(E,delta) meets (6), then (7) is AUTOMATIC from the original dimension count n delta<=e E.

Proof: choose d0=b0,z=a in the retained homogeneous growth, h=floor(r v/delta)<=r-1. Each row has E0/delta private owners and h shared owners overall. Their total exactly r E0/delta+h=floor(r E/delta) fits beta0 by (6). The subset-sum hypothesis delta<=b0+a-4 follows from b0>=delta+1,a>=4; the private slots are isomorphisms. Other growth hypotheses r<=a-2, delta<=b0-1, h<=r are explicit. After v growth steps, kernel [h delta-r v]_+=0. Smaller counts at FINAL dimensions follow by dropping participating labels while retaining all radial pairs (not by deleting radial equations). The same proof applies to every tail width 1<=t<r since its count does not exceed (6). All packet witness opens coexist on the common irreducible space of n true radial pairs; owner lists are disjoint but each witness includes the others as radial equations. Give coefficient rows disjoint supports to packets. Condition (7) gives an integer allocation of all n owners within their packet capacities. Thus the actual whole Gale map injective and actual original Jacobian onto. If r E/delta is integer, the right side of (7) is floor(e E/delta), and the required inequality holds from the dimension budget. QED. If v=0 the earlier subset-sum argument alone suffices, under delta<=a+b-4, without a growth hypothesis.

**Corollary (unbounded high-defect band).** EVERY strict H3 format with
    delta>=a-1, delta>=3, b>=2 delta,
    delta/gcd(E,delta)<=a-2
is proved by Theorem 2. In particular delta can be arbitrarily larger than a, provided the primitive width is small. The proof is symbolic: b0>=b-delta+1>=delta+1. For r<=a-2 in the stated range, r E/delta<= (a-2)E/delta, while
    beta0 >= (a-1)(b-delta)+1-delta.
At b=2delta, this last bound is (a-2)delta+1. The former bound on owner count is (a-2)(3+(a-2)/delta)<4(a-2), because delta>=a-1. For delta>=4, the latter strictly dominates. For delta=3 the only eligible a=4; primitive width then must be 1, v=0, and subset-sum alone handles it (or directly beta0>=E/delta). For increasing b the slope of the lower bound beta0 is a-1 and the slope of the count bound is (a-2)/delta<a-1. Hence (6) for all b>=2delta, while (7) automatic by primitive choice. 
For a concrete infinite high-defect family, take a=5, even t>=6, delta=t, b=7t/2-3, E=9t/2, n=ab-E=13t-15, and c=floor(7n/9). Then L=a+b-2=7t/2, n L-c E is in [0,E), and E<a+b+c-2 since c>t. The ceiling is n. Also b>=2t, c>b, c<P=4(b-1), and the primitive width is 2<=a-2. Each assertion follows by the displayed formulas (e.g. c>=7n/9-1, and c<7n/9+1); all hold already at t=6 and the linear margins increase with t. Thus these original formats are full for unbounded t even while a=5 remains fixed. This is just one application, not a claim of individual historical novelty.
Important: the first near-boundary source already covers delta<=a-2, and multi-slot paper had some high-defect families. The general packet arithmetic gate (6),(7) is deduced from those prior mathematical inputs, not an entirely new full proof. If their cited fixed seeds or paper-level arguments were to fail independent verification, Section 8 would inherit that defect; Sections 1--6 do not rely on them.

## 9. Relax growth dimension by the retained joint-restriction lift

A further pure-packet gate drops the restriction b0>=delta+1 even at high defect. We use the precise joint lift in the retrieved near-boundary manuscript, Section 2, equation (2): at radial dimensions a,d, restriction of owner forms to annihilate a p0-dimensional subspace of A gives generic relation-kernel dimension rho_V; growing d by one gains at least min(r,a-1-p0,rho-rho_V) rank on r coefficient rows. The restricted owner dimensions are [delta-p0(d-1)]_+. This is an existing symbolic deformation theorem on actual radial pairs. The retrieved near-boundary rank theorem (4) for positive delta'<=min(dimensions)-2, using its fixed seeds, is also a retained input here.

**Theorem 3 (joint-restriction packet).** For arbitrary delta>=1, let v,E0,b0,beta0 be as in Section 8. At the base assume b0>=4, delta<=a+b0-4, and choose integer p0 in [1,a-2]. For a packet width r<=a-1-p0 let m=floor(r E/delta), require m<=beta0. Put
    delta0'=max(0,delta-p0(b0-1)), E0'=E0-p0*b0.
Require either delta0'=0, or all
    a-p0>=4, delta0'<=min(a-p0,b0)-2, m*delta0'<=r E0'.    (8)
Then every m'<=m participating label count has injective generic actual Gale columns at the target, with all n radial pairs retained. Also every tail width t<=r obeys the same conclusion if (8) holds with floor(tE/delta) and t in place of m,r. A convenient uniform sufficient alternative to the last inequality in (8) is E*delta0'<=delta*E0', which automatically holds for all widths at once if true. Use the same global packet inequality (7) when all widths in the chosen partition satisfy their local gates.

Proof: at b0, E0 divisible by delta and subset sums give exact rank min(m delta,r E0) by grouping; extra owner labels if superabundant at base can be padded. At each step with d=b0+j, put delta'=[delta-p0(d-1)]_+ and E'=a+d-2+delta-p0 d. If delta'=0, the restricted owner spaces vanish. Otherwise the a-p0,d projected radial directions are generic independent quotient projections, have the retained near-boundary defect delta', and all m labels fit the actual beta count (already fit at base); delta'<=min(a-p0,d)-2 since the defect decreases and d increases. Their relation map is injective because m delta'<=r E': while delta'>0, r E'-m delta' increases by p0(m-r)+r>0 each step, as m>=r. Thus rho_V=0 at every step. The lift gains min(r,rho) using r<=a-1-p0, so rank remains maximal and after v steps kernel [m delta-r E]_+=0. Smaller m' follow by deleting participants at target without dropping radial equations. The proof for a tail repeats the same argument with its width. Packets coexist by common rank opens as in Section 8. QED. If v=0 no lift is needed, subset sums suffice. This gate handles some high delta where the independent restriction condition of the homogeneous-row proof fails, but is still not automatic for arbitrary H3.

## 10. Reproducibility and limitations

Run `python check.py` and `python packets_check.py` from this directory. The logs record exact arithmetic and finite-field rank tests, not randomized evidence substituted for a symbolic theorem. The finite arithmetic census (4<=a<=32, a<=b<=60, b<c<=400, c<P) contains 354095 strict formats, of which 3126 have delta=1 and 2464 have delta<=0. The high-defect subcensus delta>=a-1 contains 325262 formats, of which the combined packet/divisibility gate accepts 25589; 20242 of those have delta>a. The joint-restriction gate adds zero formats beyond those accepted by the preceding gates in this particular census. These counts are not a novelty census relative to *all* earlier methods. The prior proofs on which Sections 8–9 depend are not formally verified here. The residual higher-defect cross-family complementarity in Section 6 is still open in this manuscript; neither the original official H3 nor the whole Friedland conjecture is proved here.
