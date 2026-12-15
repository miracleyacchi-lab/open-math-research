# RECT-H3: crossing-hole pair cycles, exact double occupancy, and simultaneous independence of L ghost families

2026-12-15 JST. Continuation of `friedland_h3_critical_lines_and_packets_20261215.zip` (local `h3_critical_lines/PROOF.md`, Sections 4 and 6). This is NOT an unrestricted proof of H3. We prove actual unrestricted-parameter mixed rank theorems, a new symbolic full sector at high defect, and substantially stronger constraints on a hypothetical remaining relation. The elementary pair-cycle proof below does not rely on the old finite-seed rank results.

## 1. Setup and exact intersections

Work over C with bilinear, not Hermitian, evaluations. Let a,b>=4, L=a+b-2, take R generic actual pairs (x_i,y_i), R<=ab. Let W=ann(span(x_i tensor y_i)), E=ab-R, delta=E-L. For 1<=m<=R selected labels put K_i={F in W: F(x_i,-)=F(-,y_i)=0}. Then dim W=E, dim K_i=[delta]_+. The genuine Gale map of width e is

    Psi: direct_sum_(i=1)^m K_i -> C^e tensor W,
         (F_i) -> sum_i g_i tensor F_i.

We study this map for arbitrary width, number of participating labels, radial count and dimensions. The g_i are independent freely generic coefficient vectors, realized by an actual relation matrix whenever e<m. Remaining R-m labels are ordinary radial evaluations, not participating in this map.

For any set I of k labels, projecting A and B onto the quotient by the corresponding factors gives the exact generic dimension

    dim intersection_(i in I) K_i
        = [(a-k)_+ (b-k)_+ - (R-k)]_+.                 (1)

The k own radial evaluations vanish identically in the quotient. The remaining R-k freely generic projected rank-one evaluations have maximal rank. This is elementary by a coordinate-product witness on the quotient. All finitely many such quotient statements hold simultaneously on the common irreducible actual pair space.

In particular, for two distinct labels, at positive delta

    dim(K_i intersect K_j) = [delta-L+2]_+.
    dim(K_i+K_j) = 2delta-[delta-L+2]_+.               (2)

When delta>=L-1, the latter dimension is E-2. Its two missing equations are EXACTLY the cross evaluations

    F(x_i,y_j), F(x_j,y_i).                            (3)

Indeed both K_i,K_j satisfy both cross evaluations. The pair's four products including the two radial diagonals can be specialized to independent coordinate products, and the remaining R-2 freely generic products preserve independence of the two cross products modulo the radial span since E>=2. Thus (3) gives a full two-dimensional quotient of W/(K_i+K_j), not a generic-subspace assumption.

## 2. Pair-cycle correction at arbitrary width

**Theorem 1.** Let e>=2, e<m<=min(2e,R), and delta>=1.

(a) For delta<=L, Psi is generically injective.

(b) For m=2e and EVERY positive delta, the exact rank is min(m delta,e E).

(c) For delta>=L and m>=2e, the exact rank is e E.

Proof. For delta<=L-2, put m-e pairs and 2e-m singletons in distinct coefficient rows. In each pair row the two spaces intersect trivially by (2), so injectivity follows. More generally if m<=e, use independent rows with no pairs.

Now delta>=L-1. Put q=m-e, u=2e-m. Initially pair rows j=1,...,q each contain two labels (i_j,i'_j), both with coefficient vector e_j. The u other rows contain one label each, with the corresponding coefficient vector. The map kernel consists of independent pair relations (F_j,-F_j), where F_j belongs to D_j=K_(i_j) intersect K_(i'_j), dim d=delta-L+2. Singletons have no initial kernel. Quotient by the initial map image: each pair row has exactly two cross-test coordinates (3) and each singleton row has quotient W/K_i (dimension L).

Suppose q>=2. Choose any fixed-point-free permutation sigma of the pair rows (e.g. a cycle). Perturb ONLY the first coefficient in each pair:
    g_(i_j)(eps)=e_j+eps e_(sigma(j)),
    g_(i'_j)(eps)=e_j.
The derivative on the initial kernel modulo the initial image is a direct sum of maps on distinct rows, one for each j:
    D_j -> C^2,
    F -> (F(x_(i_sigma(j)),y_(i'_sigma(j))),
          F(x_(i'_sigma(j)),y_(i_sigma(j)))).

Each map has exact generic rank min(d,2). To verify this assertion use the quotient by the two directions of the SOURCE pair on both axes. Its dimensions a-2,b-2 are >=2. The two RECEIVER diagonal products and two cross products are independent generically by a coordinate 2x2 witness, all other projected radial products are freely generic. Thus adding the two cross evaluations to the radial equations changes the dimension of D_j from d to [d-2]_+. This is a simultaneous genuine-pair statement by intersection of nonempty opens; it does not require independent source spaces or independently chosen radial data for different rows.

Elementary first-order rank lemma: for a linear family M(eps)=M0+eps M1, its generic rank is at least rank(M0)+rank(ker M0 -> coker M0 induced by M1). Proof: choose bases putting M0 into identity plus zero blocks, then the lower-right block at first order is the induced map. A minor of size rank(M0)+s, where s is the rank of that block, has leading coefficient eps^s times a nonzero minor. Thus there is an actual finite nonzero eps witness. Applied here this reduces the Gale kernel dimension from qd to at most q[d-2]_+.

For q=1, since e>=2 there is at least one singleton. Perturb the first member of the pair into that singleton row. Its quotient map D_1 -> W/K_k has kernel K_i intersect K_j intersect K_k. From (1) this kernel has dimension [(a-3)(b-3)-(R-3)]_+ = [delta-2L+6]_+. When delta<=L this is zero, because L>=6. This proves (a) in the final case q=1. For q=0 the statement is trivial.

For m=2e, q=e>=2. If delta>=L-1, the lower bound on rank just proved is
    m delta-q[delta-L]_+ = min(m delta,e E);
the opposite bound is the domain/codomain dimension count. For delta<=L-2 the disjoint pair construction was already injective. This proves (b). If delta>=L, the m=2e result spans the entire coefficient space. Adding further participating labels with all radial constraints retained preserves span and proves (c). All cases use freely variable actual pair factors; the structured G at eps=0 has full row rank already and so does generic G(eps). QED.

The restriction e>=2 is necessary: for e=1,m=2 and delta>=L-1 the exact rank is E-2, NOT the expected rank. Treating generic conormals as arbitrary generic Grassmannian subspaces would miss this obstruction.

## 3. A stronger bound with arbitrary singleton routing

**Theorem 2.** Retain delta>=L-1, q=m-e>=2, u=2e-m>=0. Assume R>=max(a,b). Give source pair j a disjoint group of t_j singleton receivers, where 0<=t_j<=min(a,b)-2, sum t_j<=u. Then the generic Gale corank (kernel dimension) obeys

    corank <= sum_j H(t_j),
    H(t) = [ (a-2-t)_+ (b-2-t)_+ - (R-2-t) - 2 ]_+.  (4)

Proof. In the same deformation add eps times each assigned singleton coordinate to g_(i_j) along with the pair-receiver coordinate. The induced map on the initial kernel continues to split into separate source maps because every receiver is used by at most one source, and a pair row never equals a singleton row. The kernel for donor j is now the intersection of its own two K_i, the t_j receiving K_i, and the two cross equations of its successor pair. Quotienting by the 2+t_j own/receiver directions gives (a-2-t_j),(b-2-t_j) axes. In quotient dimensions >=2, the two cross products add two generic independent scalar tests up to saturation by the same fixed-2x2 witness; all other projected radial products generic. If either quotient dimension <=1, the projected radial count R-2-t_j is already at least the quotient product dimension because R>=max(a,b). The intersection is then zero. This proves (4) through the rank lemma. QED.

Take a<=b w.l.o.g. If u>=q(a-2) the theorem yields zero, otherwise write u=q t+v, 0<=v<q. Allocate t and t+1 receivers, giving

    corank <= (q-v) H(t) + v H(t+1).                   (5)

This allocation minimizes the bound among all such disjoint singleton routings: H(t) is nonincreasing with nonincreasing marginal decrease on 0,...,a-2 (the quadratic before truncation is convex there, and truncation at zero preserves convexity). It is an upper bound on the true corank, not an assertion that no further mixing can improve it. This is valid at arbitrary positive defect in the stated range, even when it exceeds both radial dimensions.

## 4. Consequences for strict rectangular H3

Official H3 dimensions 4<=a<=b<c<(a-1)(b-1). Put n=ceil(abc/(L+c)), e=n-c, R=m=n, delta=ab-n-L. n>c, and n delta<=e E exactly from ceiling. If n>=2c and delta<=L, Theorem 1(a) proves H3 (delta<=0 elementary). In particular the ENTIRE delta=L band is proved: e L>=c delta automatically implies e>=c. There is no assumption on parity, ratio, prime factors, perfect vs rounded budget or upper sizes. The same applies at delta=L-1 when n>=2c. If delta>L then e>c, so (4),(5) give a genuine universal upper bound in ALL of that remaining range with q=c,u=n-2c. In general (5) does not vanish at the original budget. It is not a full proof for high defect. If n<2c and delta<L, old near-boundary and other retained approaches remain relevant.

An illustrative perfect infinite family with delta=L: any even a>=8, even b>=a (large enough for c>b), set n=ab-2(a+b-2), c=n/2. Since a,b even, c integer and n(L+c)=abc. For example a=b>=8 yields c=(a-2)^2/2 >=18>b; generally c-b=(a-4)b/2-a+2>0 in this range. Also c<P=(a-1)(b-1) by direct comparison. This is a genuinely unbounded high-defect sector, not a repeated finite computation. Other earlier methods may already cover individual members.

The nonzero actual Jacobian minor of size abc has total degree <=2abc. Successive univariate root bounds yield a nonzero point with all integer coordinates in {0,...,2abc}, so each proven H3 format also satisfies the exact bounded-integer formulation.

## 5. Uniform ghost families without all-family independence

Reuse the exact ghost construction from Sections 4 and 6 of `h3_critical_lines/PROOF.md`. Let original positive defect be delta, add delta independent ghost evaluations, and call W0 their common kernel in W (dimension L). The evaluations restricted to K_i are bijective; denote normalized owner lines by ell_ij. For each j, let V_j=span_i g_i tensor ell_ij. The earlier critical-line theorem gives dim V_j=n on a common open using n<=e(L+1). Set U_j=V_j intersect (C^e tensor W0); each U_j has dimension c. The exact corank formula is
    delta*c - dim(sum_j U_j).

**Theorem 3.** For EVERY strict H3 format with delta>=L and EVERY subset J of at most L ghost families, the sum of U_j (j in J) is DIRECT.

Proof: let k=|J|, retain the delta-k ghost evaluations outside J as nonparticipating radial pairs. The resulting genuine radial count is R_k=n+delta-k=ab-L-k; owner spaces are exactly the k-dimensional spans of ell_ij for j in J. Since delta>=L gives e>=c, n<=2e. Theorem 1(a) applies at defect k (e>=2). Thus the direct-sum map on all these owner lines is injective. Therefore the V_j for j in J sum directly (including their U_j). Every set J has this nonempty rank open on the common original+ghost factor space, and all finitely many opens meet. QED.

Consequences: if an original nonzero conormal relation exists at delta>L, its expression in the normalized ghost basis MUST involve at least L+1 distinct ghost coordinates. No relation supported on <=L families can persist. Also corank <=(delta-L)c, with the singleton bound (5) at least as sharp. This is stronger than the previous individual-family independence and does not reuse finite-seed near-boundary results. It does not prove all-family independence for delta>L: the dependence among more than L of the families remains to be eliminated.

## 6. Exact subset sums at every positive defect

For delta<=L-2, the retained paper `friedland_h3_near_boundary_PROOF.md` (Library libfile_fde3_f-22340d84a4a08191b9f672dca42ee7ef_d793ecd50af08191a0a41d7e23b43661), Section 3, proves dim(sum_(i in I) K_i)=min(E,|I|delta). That paper was reread this turn. This portion depends on its fixed seed records, not reverified today.

For delta>=L-2, here is an independent elementary three-space proof, followed by deletion of nonparticipating radial evaluations. At delta0=L-2, R0=(a-2)(b-2)+2. Fix three marked owners as matched coordinate pairs 1,2,3. Write A0=a-3,B0=b-3. The R0-3=A0 B0+A0+B0 remaining scalar radial products can be all free-rectangle coordinate products, (e1+e2) tensor each free column, and each free row tensor (e1+e2). After quotient by any one marked owner factor pair these tests, plus the two other marked diagonals, are independent (different free supports or separate marked diagonals), so each K_i has its expected dimension. In a relation F1+F2+F3=0, the marked 3x3 rectangle vanishes (on offdiagonals only one summand was allowed, and on diagonals radial equations apply). All free-rectangle entries vanish by the radial tests. In every free column, the mixed test e1+e2 kills both marked rows 1,2, because F1 is zero on row 1 and F2 zero on row 2; row 3 contributes at most one relation degree. Analogously every free row allows at most one marked-column degree. Therefore relation space dimension <=A0+B0=3 delta0-E0, exactly the opposite dimension lower bound. Thus three K_i span W at delta0.

For delta>=delta0 with R>=3, start with the desired R generic actual pairs and add delta-delta0 generic auxiliary radial pairs (nonparticipating). The previous rank-open condition gives three-space fullness at R0. Delete auxiliary labels one by one. At each deletion W and each of the three K_i grow by exactly one dimension by the elementary generic dimension formulas, and each contains its previous version. Since the old W was spanned by the old three K_i, and at least one enlarged K_i contains a direction outside old W, the new W is spanned. All triples are handled by symmetry. For singletons and pairs use (2). Thus the exact general formula for every nonempty I (with availability of labels understood) is

    |I|=1: delta
    |I|=2: 2delta-[delta-L+2]_+
    |I|>=3: min(E, |I|delta) for delta<=L-2 (retained),
              E for delta>=L-2 (independent proof).

In particular for delta>=L-1, treating even a pair of true conormals as general free subspaces is mathematically false. The crossing-hole perturbation is specifically what repairs these two missing dimensions in the multicoefficient map.

## 7. Source and validation notes

- Official problem: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; root https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical .
- S. Friedland, https://arxiv.org/abs/0805.3777 .
- Abo, Ottaviani and Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 .
- Previous local critical-lines, row-Gale, reflection, uneven-grid, pole-transfer, three-arm transfer and column-completion papers were inspected; retained near-boundary paper was read §§1–8. No complete archive-wide novelty audit.
- `check.py` constructs actual radial and owner spaces over GF(1009), computes both pair-hole and singleton quotient ranks, and checks the finite deformation G. It tests the predicted upper bound and exact double-occupancy saturation where present. The arithmetic census is supplementary. Sampled finite checks are NOT evidence substituted for the all-parameter proofs.
- The final log records 100 mixed controls (51 zero bounds and 49 positive bounds), 8 original full controls and 10 actual L-family ghost-restriction controls with nonparticipating radial labels. Initial unrestricted-size test was slow; the final script limits actual matrix size while preserving the full arithmetic census. The full theorem 1(a) sufficient gate n>=2c, delta<=L accepts 2529 of 354095 formats in the scan 4<=a<=32, a<=b<=60, b<c<=400, c<P; 2526 are in delta=L-1 or L. These are applicability counts, not new formats after all earlier proof methods are subtracted. No Lean validation or upstream submission. Remaining work: arbitrary greater-than-L ghost-family compatibility and other sectors not meeting the adequate width condition.

## 8. Current official residual status

The live H3 page now shows a checked reduction R1, with H1 proved and H2 open. The exact residual H2 (https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2) excludes (a,c)=(4,b+1),(5,b+1), and the families (a,b,c)=(4,2k,2k+2),(6,2k,2k+4). The rank proofs here target the stronger original H3, so no such exclusions are used. Within the same scan, the official residual consists of 353925 formats, of which the sufficient gate n>=2c, delta<=L handles 2524. The official residual remains open; this package has not been submitted.
