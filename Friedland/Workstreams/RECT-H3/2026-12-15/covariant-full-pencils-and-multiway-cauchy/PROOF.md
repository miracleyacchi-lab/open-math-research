# RECT-H3 G44 — covariant full receivers, Cauchy-supported multiway pooling, variable-length local blocks

2026-12-15 JST. Mathematical partial theorems, not unrestricted H3. Initial common head 22812077ae3a77cd2aa3cd4830059b0c3d90e3ad; both common ledger and RECT-H3 proof trace read. Parallel work c1cb948938b4269fa09597920bf286ae669fc7d5 proves all strict E=2b by a different actual simultaneous first jet. We do not claim that our covered formats are disjoint from that or every earlier result.

## 0. Data and actual tangent rows

A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1). R=ceil(ABC/(L+C))=sm+q, 0<q<s. Either non-largest axis may be A. Two-plane groups have M_h=m or m+1 actual labels, q high; K_h=2B-M_h>=2, D_h=M_h-B>=0. Use G39 actual tangent degeneration/normalization and the G41S subset rank/mixed-count arguments. For source h, full receiver set F_h costs f_h=sum_{f in F_h}(K_f-2)<=D_h, residual d_h=D_h-f_h; the usual partial source sends only to one other non-full target g unless specifically split in §2–3. At a target of dimension K=K_g let J=B-K.

The quotient pencil (P1,P2): C^B -> C^K represents the annihilator of own radial products. Ordinary rows at label i are P1 y_i and P2 y_i tensored with projected z_i. For w in ker Y_h a true completed partial divided-difference row modulo ordinary rows is

    sum_{j != i} w_j [P1 y_j(v_{j,1}-v_{i,1})
                   + P2 y_j(v_{j,2}-v_{i,2})]/(t_j-t_i)

tensored with z_i. Full perturbation t_i^2 e1 gives completed vector P_{f,1} Q_m w, Q_m=Y_h diag(t_i) (as a map on ker Y_h), modulo the full receiver's two ordinary vectors at i. Consequently the shared normalization is the common kernel of the full quotients of these vectors. G39 lifts these actual normalized row tests to the original tangent matrix and integer grid. G41D proves ordinary completion from scalar capacity when the exact selected rank of all full-count main donors has been established. G43A/B prove diagonal rectangular single-source and pooled rank with an earlier shared extra-axis condition.

## 1. G44A: covariant full receivers — removal of the two-extra-axis loss and saturated case

For a pool H of partial sources to one target g, select n_h labels of each. Define

    d*_h=min(d_h+2,K), c_h=n_h*d*_h, lambda_h=floor(c_h/K), r_h=c_h mod K.
    H*={h:r_h>0}; H+={h in H*:d_h>0}.

Require F_h intersect H* empty for h in H+. This is a sufficient nonincidence condition; no condition on full edges of ordinary-only fractional sources is needed for this pooled rank test, since their derivatives are not used. A full receiver is shared if it belongs to >=2 F_h with h in H+. Let f_sh,h be the sum of its shared full costs at source h. Exclusive full receivers are those used by only one derivative-positive fractional donor. Full edges of other sources do not require conditioning on their rank tests: their own normalization and rank opens are imposed in the unrestricted raw parameters after this pool witness.

Assume sum lambda_h<l (otherwise shorter private chunks via G41S fill l). Put t=l-sum lambda_h, T=sum r_h. We obtain exact actual pooled rank

    min(sum c_h, K*l)                                           (1)

in either of the following cases.

(A) For every derivative-positive fractional source using shared receivers, f_sh,h<=J-1. This improves G43B's f_sh,h<=J-2, with no dimension gate for sources without shared receivers.

(B) No shared extra-axis cost condition. Let H_good consist of fractional sources having no shared full receivers, ordinary-only fractional sources, and those with r_h>=d*_h. If

    #H_good >= min(t, max(0, T-(K-1)*t)),                         (2)

then (1) holds, even when f_sh,h=J. In fact f_sh,h<=J is automatic for h in H+: D_h<=J+1 by mixed counts, f_sh,h<=D_h-d_h<=J. Thus (B) permits the saturated case without a local extra-axis hypothesis, at the price of an explicit residual incidence budget. The condition is sufficient, not claimed necessary. K=2 is ordinary-only, and K=3 has no fractional derivative-positive source, so their exact pools follow from the ordinary/G43 arguments.

### 1.1. New genuine covariant shared pencils

Fix the partial target pencil as in G43A, P1=[I_K 0], P2=[diag(alpha) 0]. Use shared full pencils of either of two types. Their first two output coordinates are designated ordinary coordinates, the remaining K_f-2 are tags. For type A use a common coordinate a in the last J middle axes and a coordinate b in the first K active axes. For type B take a,b distinct active axes (fix a=1,b=2, in one-based coordinates). Shared full maps have the form

    P_{f,1} y = (y_a, 0, Q_{f,1} y_extra),
    P_{f,2} y = (0, y_b, Q_{f,2} y_extra).

For A the tag maps are arbitrary generic on the extra axes except a (J-1); for B on all J extra axes. The tag maps vary independently for each shared receiver. The dimension of a tag map's output fits its allowed space under the corresponding local shared cost bound, including K_f-2=0. As in G38, a generic tag pencil in that dimension is realizable by independent radial products (square simple spectrum when equal). If its support dimension is j0 and tag dimension k0, it contributes 2j0-k0 products. Include one pure radial at each common coordinate a,b (first factors respectively (0,1),(1,0)), and two distinct first-factor directions at every completely unused coordinate. The resulting 2B-K_f radial products are independent, span the full kernel, and realize the actual quotient. The two exceptional slopes zero and infinity are harmless: these recipients are not fractional sources being evaluated here, and the unrestricted generic raw factors may be perturbed afterward. Thus this is a genuine quotient family, not arbitrary non-realizable row data.

On the open y_{i,a} y_{i,b} != 0, the full normalizer equation for this receiver is exactly

    P_{f,1} Q_m w is proportional to P_{f,1} y_i.                (3)

Indeed the second ordinary output of P_{f,1} Q_m w is zero, so its expansion along the ordinary pair cannot use P_{f,2} y_i, whose second ordinary output is y_{i,b}. Thus the full kernel depends on P_{f,1}, not on b or P_{f,2}, on this open. In type A it is invariant under all independently scaled/permuted active coordinates of a source. In type B it is invariant under arbitrary active diagonal scalings and all active permutations fixing a. This last invariance need not preserve the second common coordinate exactly: nonzero y_{i,b} is an open condition, and (3) is independent of b.

For either type, under ANY invertible active diagonal transformation S of middle coordinates (identity on extras) there is an invertible output diagonal T_f such that P_{f,u}S=T_f P_{f,u} for u=1,2. This preserves full quotient kernels exactly, including when several sources share f. The shared matrices themselves are not changed. Exclusive full receiver maps are compensated by P_{f,u}->P_{f,u} S^{-1}. Nonincidence permits independent changes at all fractional source groups (no compensating quotient belongs to a fractional source).

### 1.2. Single-source selected rank on both new families

We prove min(n*d*,K*l) for each derivative-positive source on the same appropriate shared family, independently of the other sources' rank opens. Use G43A's monic interpolation/bin proof. For a particular source, specialize its generic tag maps to distinct extra-axis tags for its shared full marker predecessors, exactly one tag per full cost. The tags fit J-1 in A and J in B; only the per-source sum matters. Every other retained coefficient vector has zero components on those tag axes; the shared tag maps vanish on other axes. Shared full quadratic marker derivatives are then their tag basis directions. The common a,b ordinary outputs have rank two on the open where those two components of all y_i are nonzero.

In A allow the common extra a component in the initial retained block, excluding all partial-marker predecessors and tagged predecessors. There is enough room to complete all retained coefficient vectors to a basis in the complementary B-f_sh,h-1 dimensions, because this is at least K. The active projections of all untagged vectors are free. P_{f,1} at every partial-marker predecessor is zero in each shared receiver, hence full normalization has exactly the required independent marker pivots and leaves precisely the partial markers. The exclusive maps remain freely assignable on the coefficient basis as in G39.

In B the common a coordinate is active. Use G43A's two ordinary bins, first and third in a cut; choose a coordinate of a full column in the first ordinary bin to be a. Every derivative bin polynomial has zero component on that coordinate (the full column crosses no cut). In a balanced layout choose any ordinary whole column. Thus each partial-marker predecessor has P_{f,1} image zero in all shared receivers. A common b component may occur anywhere, since P_{f,1} annihilates it. The tagged full predecessors have zero active components; other non-shared full predecessors can also be taken zero at the common a coordinate in the initial witness. Their full quotient maps independently assign the pivots. In the clipped or l>=n case of G43A choose a among the two constant ordinary directions, excluded from the partial derivative predecessors. All these assignments fit the retained basis: with f_sh,h tag vectors, the remaining B-f_sh,h coordinates include all K active ones, and the common a restriction on partial predecessor vectors still leaves at least one initial coefficient position free to carry a. In the actual bin coefficient space, the open of invertible coefficient bases is nonempty even with these zeros. Initial coefficient choices can be perturbed to ensure both common components at every label are nonzero, maintaining the required predecessor zeros and the nonzero bin rank minor. Equivalently first work with abstract coefficient vectors, establish the bin minor under the imposed zero restrictions, and intersect with invertibility and common-evaluation opens there. After a basis is chosen, exclusive full maps can be assigned on it. The G39/G43 marker extraction ensures the same full pivots at all labels.

Thus G43A's rank proof is valid in either family. Ordinary-only sources ignore their full normalizers for the pooled ordinary rows, and their separate full pivot tests are imposed in unrestricted actual parameters after the rank witness. No simultaneous tag coloring is assumed: for each h the special tag allocations prove a nonempty open in the same irreducible shared-pencil/source parameter family. Intersect the finite opens. Both private rank K*lambda_h and full rank c_h follow with the indicated third dimensions.

### 1.3. Coordinate minors, in particular the saturated case

Let V_h be the residual subspace of dimension r_h in C^K of the row space after eliminating the lambda_h private third blocks, as in G42A/G43B. On type A, (3) provides the full active permutation symmetry of the actual normalized rank tests; replace alpha and permute source middle active coordinates, compensate exclusive full quotients if needed. The shared P1 is unchanged, and P2 is irrelevant to (3) on the nonzero ordinary open. Every r_h-coordinate minor of V_h is therefore nonzero generically, by the same nonempty open argument as G42A.

For type B, we show that every r_h-coordinate projection NOT containing a is generically invertible, for h with r_h>0. If the source has no shared receivers or is ordinary-only the old permutation argument gives all minors. Otherwise d*=d*_h<K (clipped d*=K gives r_h=0). Put ell=lambda_h+1, n=n_h; n*d*=K*lambda_h+r_h<K*ell. The kernel N of the selected-row matrix in the dual K by ell block has dimension K-r_h. We claim there exists a rank witness in the actual B-family with N having nonzero projection on row a (as a functional on the third coordinates). For ell>=n, use G43A per-label independent directions in d* coordinates avoiding a; perturb the initial ordinary coefficient to make y_{i,a} nonzero and preserve the nonzero projection of N. For ell<n use the UNDERFULL bin layout of d*>=3 complete bins of length n in K columns of length ell. This time reserve first and LAST bins as ordinary; they are disjoint since an intervening complete bin has length n>ell, and both have width>=2, so G43A's initial block width bound applies. If the untested tail contains an untouched entire column, choose that column as a (its projection can be perturbed into the initial coefficients if needed); otherwise choose the last outgoing split column (in the last ordinary bin, not in any derivative bin, since last bin length>ell). G39/G41S's endpoint transport gives tail projection injective on N, and exact rank gives dim N equal to the number of untested tail slots, so tail projection is an isomorphism onto the space of those slots. In particular a tail slot in column a can be nonzero. This rank witness respects derivative predecessor zeros in coordinate a and can be perturbed as in §1.2 to actual full basis and shared pivots. Hence nonzero projection of N on a is a nonempty open on the full-rank locus.

For generic private/extra third splitting, N evaluated on the residual third direction has some nonzero a component. It is V_h's annihilator, because private elimination has rank K*lambda_h. This excludes e_a from V_h; i.e. projection of V_h off coordinate a is injective. (The required private rank is separately nonempty by §1.2; we do not claim a particular tail witness already has this private rank.) Some r_h-coordinate minor avoiding a is therefore nonzero. Permutations of the other K-1 active coordinates, using (3) and variable alpha, give a nonempty open for EVERY such minor, intersecting all simultaneously.

For h with r_h>=d*, at a selected label i choose its third vector as the extra direction, then quotient it out. On the other n-1 selected labels the private rank is K*lambda_h by §1.2, since (n-1)d*>=K*lambda_h. The full n-label rank c_h and this quotient rank are simultaneously generic: start with free projected third vectors, quotient by z_i, and change basis to put z_i on the extra coordinate. The ordinary P1 y_i row lies entirely in the extra coordinates and has nonzero a component (required in shared full pivots). Thus V_h's projection onto a is nonzero at such a rank witness. This is an open condition, and some r_h-coordinate minor containing a is nonzero. By permutation of the other active axes every such minor is generically nonzero. This proves the stated good-donor property. We have NOT proved this inclusion property in type B for every source with 1<=r_h<d*.

### 1.4. Pooling

For A use G43B's cyclic balancing with any r_h coordinate subset. For B, with T=sum r_h and t shared third dimension, choose w=min(t,max(0,T-(K-1)t)) good donors to include a in their coordinate sets. For remaining incidences distribute cyclically over K-1 axes other than a. Each source has at most K-1 residual dimensions, so no set contains a duplicate. If T<=Kt, every coordinate incidence is <=t (because the remainder T-w<=(K-1)t). If T>Kt, the a incidence is t and each other axis occurs at least t times. This gives sum over axes min(incidence,t)=min(T,Kt) in both cases. All the needed coordinate minors are nonzero on the same irreducible family by §1.3.

Now perform G43B's independent source torus degenerations (1 on chosen coordinate set, tau on the rest, identity on extras); shared full normalizers invariant by covariance, exclusive full recipient maps compensated. Actual private-rank blocks stay full and residual vectors limit to chosen coordinate vectors. Put each source's extra third vector along a direction in general linear position in C^t, so the limiting residual rank is the above balanced sum. Add private columns. Nonfractional private-chunk sources have independently nonempty rank opens in the unrestricted space after this pool witness as in G43B. This proves (1). Global completion uses G40/G41D under their full-count main-donor hypotheses. Neither all-format graph existence nor arbitrary fractional-donor/full-receiver incidences is concluded.

## 2. G44B: variable-length local blocks and multiple support markers

Let B>=K>=3, d>=3, r>=1, Kd-r even, n=(Kd-r)/2. There are n exterior ordinary labels including a source of M>B labels, M<=n, with a nontrivial kernel of its middle matrix. We want full Kd rank of the 2n actual ordinary rows plus r genuine partial derivative rows at any specified r labels of that source. The latter use ONE common kernel vector w, not all M-B independent derivative directions.

There is a general constructive local theorem in either case:

(I) r<d and M>=r+1 (one marker);

(II) d even, r even, d>=4, p=ceil(r/(d-2)), 3p<=K, K-3p!=1, M>=r+p (multiple markers). This includes r>=d. Write r=sum r_a of p positive even integers <=d-2, e.g. first p-1 equal d-2. 

The proof uses the following actual ordinary graph. Regard an ordinary pair at one middle basis vector as two coordinate covectors at the ends of an edge; choose the two pencil maps on that basis to give these covectors. Use one distinct middle basis vector per distinct edge type, not one per occurrence. Because the constructions use at most K<=B edge types, they factor through B. These are rank witnesses on the unrestricted full quotient-pencil variables and extend to genuine generic realizable quotients by G38. 

For (I), designate a deficient coordinate 1, with ordinary degree d-r. If K odd, put it in a triangle with edge multiplicities (d-r)/2,(d+r)/2,(d-r)/2, oriented cyclically starting at 1; r has the parity of d. The remaining K-3 vertices form disjoint pairs of degree d (one edge of multiplicity d per pair). If K even, r even; place deficient vertex 1 adjacent to vertex 2 with multiplicity d-r, and on vertices 2,3,4 use a triangle with weights r/2,r/2,d-r/2, the former incident to vertex 2. All other vertices are paired. This works also for K=4 and odd d. Orient the edge from 1 so its first pencil image is e_1. No permutation hypothesis is needed. All ordinary degrees are d except the prescribed deficit.

For (II) make p disjoint triangles, each with one deficient vertex k_a and the weights from the odd case with r_a in place of r; orient its marker edge from k_a. The remaining vertices are paired if even; if odd (at least three), use one full triangle of edge multiplicity d/2 and pair the rest. Every ordinary degree is d except at k_a, where it is d-r_a. Total ordinary slots n. For (I) set p=1,r_1=r. Each marker edge has positive multiplicity. Select one ordinary label at each marker edge, all in the source. Assign the specified r derivative labels to slots NOT incident to any deficient vertex. There are n-sum_a(d-r_a)>=r such slots, since n>=p*d (in (II) K>=3p,r<=p(d-2); in (I) K>=3,r<d). There are enough source slots because M>=r+p. Fill other slots arbitrarily.

For every label incident to deficient coordinate k_a put its projected third vector in the first d-r_a coordinate subspace; all other third vectors remain freely generic in C^d. No edge joins two deficient vertices. At deficient coordinate k_a its d-r_a ordinary vectors can span precisely this subspace. At every regular vertex the d incident third vectors are generically independent: the vertex is adjacent to at most one deficient vertex and at most d-r_a of its vectors have that subspace restriction; the rest are free. Each rank assertion is an explicit nonzero minor on this common linear third-factor specialization. They intersect. Thus the ordinary rank is 2n=Kd-r, with residual variables only in the last r_a coordinates of each deficient vertex.

Perturb the shared source only at the designated markers j_a in the target first-plane direction e1. Work on the open where its actual middle kernel has a w with every specified marker component w_{j_a} nonzero (indeed generic Y gives a kernel not contained in any coordinate hyperplane). Use perturbation amplitude 1/w_{j_a} at each marker. At every selected (nonmarker) label i, its actual derivative row then has vector component

    sum_{a=1}^p (P1 y_{j_a})/(t_{j_a}-t_i),

times z_i. These are actual divided differences with the SAME chosen kernel vector; no independent formal rows are introduced. At the coordinate witness P1 y_{j_a}=e_{k_a}. In each residual third-coordinate slot l, there are b_l=#{a:l is in last r_a coordinates} unknowns. Partition the r selected derivative labels into sets of sizes b_l, and specialize their z_i=e_l within each set. The resulting derivative residual matrix is block diagonal over l, with each square block a Cauchy matrix

    [1/(t_{j_a}-t_i)].

It is nonsingular for distinct slopes: a rational function sum_a c_a/(t_{j_a}-T) zero at the b_l distinct selected slopes must have zero numerator of degree <b_l, hence all residues zero. Therefore the derivative residual rank r is a nonempty open in the selected labels' unrestricted third coefficients. The ordinary rank opens also are nonempty there (the selected labels were NOT incident to any deficient vertex). Intersect them. This proves the Kd rank under the coordinate witness. The raw source Y at that witness need not have full row rank; the reduced derivative expressions above are polynomial in Y,P1,P2,Z (up to nonzero slope denominators), irrespective of w. Their nonzero determinant intersects the generic full-rank source/kernel-coordinate open in unrestricted raw factors and the realizable quotient open. There, choosing the amplitudes 1/w_j recovers the genuine rows exactly. Hence no unjustified claim about specializing an actual kernel vector at a singular coordinate witness is used.

The local theorem is arbitrary-size and works for multiple markers and truly rectangular K<B. Finite rank tests listed in the logs are independent regressions, not a size-dependent proof.

## 3. G44C: any number of coupled low targets, general m>=B

Use the mixed-count setting of §0 with K=2B-m>=3 at low targets, M=m+1 for high groups, j=s-q low groups, D=M-B. No full edges. Suppose high ordinary gate

    (K-1)(C-M) <= 2(R-M).

Define

    Delta=max(0,K(C-m)-2(R-m)), G=M*min(D,K-2),
    H0=floor(Delta/G), e=Delta mod G.

Here G>0. If e=0 and j H0<=q ordinary stars finish by G43C. For e>0 and j>=2, let v be an integer 2<=v<=j. Choose d,r satisfying either local theorem (I)/(II) of §2 and

    e<=r,    v*r<=M,
    (v-1)*d<=m,    d<=C-m,
    n=(K*d-r)/2 >= (v-1)*m+M,
    R-m-v*H0*M >= n,
    j*H0+ceil(j/v)<=q.                                         (4)

Then the actual H3 tangent witness exists. No square quotient assumption, no fixed two-receiver restriction, no fixed length d=m, and no fixed number of support markers is imposed. A shared source is allowed to provide exactly one selected derivative per label to the entire cluster; (4) ensures no duplication. This is a sufficient arithmetic criterion, not asserted to hold on all formats.

Proof. Give each low target H0 distinct high exclusive sources. Partition the j lows into clusters of size at most v, giving one other high shared source to each cluster. Existence by last condition. A singleton clears with H0+1 ordinary star donors. For a cluster of size u>=2 define actual third decomposition

    Cspace = U + V_1 + ... + V_u + W,
    dim U=m-(u-1)*d, dim V_g=d, dim W=C-m-d.

The own m third labels of its g-th low group span U+sum_{h!=g} V_h. Thus its third quotient is exactly V_g+W. Crucially for each target its own space contains all other V_h but not V_g. This overlapping own-space specialization is valid even though the low groups' own bases are not collectively independent. Each individual group has precisely m independent third vectors generically in its prescribed space. For a particular g, all other lows' projections on V_g may be freely chosen; simultaneous projections for a given owner group into its u-1 blocks are independent generic parameters and complete to its own basis with U. These are actual projections of the same third vectors.

Let x_u=n-(u-1)m-M. Nonnegative by (4). Choose x_u exterior labels outside the cluster, its uH0 exclusive donors, and shared source. They exist since R-m-uH0 M>=n. Put their third vectors and those of the shared source in sum V_g, freely choosing all u projections. Put all other exterior labels (including each low's full set of H0 exclusive high donors) in W. Each target now has exactly n ordinary exterior labels projected to its V_g local block: (u-1)m other lows, M shared, x_u others. Its ordinary rows and r selected shared derivatives have rank Kd by §2.

On W for each low the H0 full-count dedicated high sources provide gain H0*G above the pure ordinary count. The available ordinary plus derivative capacity before the local split is K(C-m)-e. Since n ordinary labels are entirely local, the W capacity is

    K(C-m)-e-2n = K(C-m-d)+r-e >= K dim W.

The exact no-full-edge rectangular pooling theorem G43B and G41D's full-count scalar completion therefore kill W on a nonempty open in this common third specialization. In verifying a particular W-block, all other donors used only as ordinary labels have free generic middle factors. No other target's rank data is conditioned on; intersect the separate nonempty open W and local rank tests in the common irreducible raw parameter space (including own-basis independence and nonzero w components). This is the same open-intersection argument as G43D, now for overlapping own third spaces and arbitrary many receivers. If W=0 skip this step.

Choose disjoint r-subsets I_g of the M shared labels, possible by u*r<=M. Each target independently chooses the marker positions outside its own I_g and first-plane perturbation amplitudes, using a single common w of the shared source kernel whose needed coordinates are nonzero. The generic rank proof in §2 is independent of these amplitudes after cancellation. For each target g multiply the shared source projections on V_g at labels outside I_g by tau. This is ONE actual scaling of the shared vectors, because the V_g are direct summands; no projection of another block is affected by that scaling. For tau!=0 all ordinary local row kernels are preserved (each row merely rescaled). W unaffected. Both ordinary and exclusive tests leave exactly r local residual dimensions per target. On the selected u*r actual derivative rows (one vector w per selected distinct source label), the combined residual matrix tends as tau->0 to block diagonal with u invertible r-by-r blocks. Its minor is nonzero for suitable tau!=0. No row is counted multiple times, even when M-B>1 or a marker in one target lies in another's selected subset. The latter component is off-block and tends to zero; derivative coefficients only depend on first/middle data, not z.

Thus the cluster clears by a genuine combined minor in the unrestricted space after lifting its specialization. Other clusters may use different third decompositions when proving their nonempty opens. Because the fixed graph has disjoint clusters and all high targets are pure ordinary, their rank opens intersect in the original unrestricted factors, then the genuine derivative/ordinary system kills every conormal. Lift by G39 to original tangent and integer grid. This proves (4).

## 4. Applications and scope

Concrete examples with (A,B,C)=(16,17,33) (two-target local d=6,r=6 uses multiple markers); (28,6,58) (rectangular K=5<B=6, two targets), (44,19,66) (three), (46,36,83) (four), (58,45,104) (five) satisfy (4); the arithmetic is checked in gates.py. The first two fail the fixed G43C unsplit star and the previously used G43D square-pair gate. The latter three require more than two targets in the specific exclusive+one-shared architecture to meet its supply budget. These comparisons are to fixed sufficient gates only, not exhaustive unproved formats. Any finite search counts and literal rank replays are regressions, not a proof for all formats or an estimate of a solved proportion.

Newly removed: one extra shared axis in A-mode, saturated cost via B-mode and incidence (2); arbitrary number of low targets, variable local third length, rectangular target, multiple markers. Still open: full receiver incidence among fractional sources, residual inclusion for arbitrary small active-mode remainders, higher derivative per label coupled splits, all-parameter arithmetic graph feasibility, odd/odd and uncontrolled general Gale/negative layers. No unrestricted H3, external referee, Lean, formal acceptance or priority claim.

## 5. G44D: kernel-tag multiway sharing — removing the one-row-per-label bound

Use §3's mixed-count star setup and high ordinary gate, e>0, j>=2. Let v in [2,j], choose d,r and marker count p according to §2 (p=1 in I). In place of (4) suppose

    e<=r,   d<=C-m,
    v*p<=D, r+v*p<=M,
    n=(Kd-r)/2 >= M,
    R-m-H0*M >= n,
    j*H0+ceil(j/v)<=q.                                         (5)

Then H3 holds. In particular the restrictions v*r<=M and (v-1)d<=m are both removed in this construction. It also removes the factor v multiplying the number of dedicated donors in the local spare-label bound. Instead it consumes kernel tag coordinates; it is complementary to §3, where D can be just one.

As in §3 assign H0 dedicated donors to each low and one shared donor of owner size M=B+D per cluster of size u<=v. At the shared source choose u disjoint sets J_g of p marker labels (total up<=D) and a COMMON set I of r other source labels. Generic kernel ker Y of dimension D projects surjectively to the up marker coordinates, because the remaining M-up>=B columns generically span B. Choose for each target g a kernel vector w^(g) whose marker coordinates are 1 on J_g and 0 on all other marker positions. These u vectors are independent, since their specified projections are independent. Perturb toward target g only at J_g, in target first direction e1 with amplitude 1. At every i in I the true partial row indexed by w^(g) has component in g exactly the sum of its p marker images over slope differences, as in §2. At every other target h of the cluster it is EXACTLY ZERO: the perturbation there is supported on J_h, w^(g) vanishes there, and i is outside all markers. This is the actual G41C support identity, no limiting cancellation needed. Consequently the same source labels I can be used in every receiver, with different actual independent kernel vectors, not counting a single row twice.

Now prove each target rank separately on the common raw parameter space, with target-specific specialization of its third vectors. In the quotient by its own m third labels choose V length d and W length C-m-d. Place the shared source and x=n-M other exterior labels in V, all its H0 exclusive donors (and the remaining exterior labels) in W. The count R-m-H0*M>=n gives these x labels outside its own group, shared group and exclusive donors. The shared source's p own marker labels and r chosen nonmarkers meet the local rank lemma; the other clusters' marker labels impose no further local restriction since they enter ordinary rows but not the selected supported derivative (the kernel projection is generic and the chosen marker values fixed). V is killed by the 2n ordinary and r pure actual derivative rows via §2. W is killed by G43B and G41D, since its capacity K(C-m-d)+r-e is nonnegative relative to the required rank, by the same arithmetic as §3. Other low groups are allowed to be singular at this target-specific specialization; return to unrestricted raw parameters and intersect all individual nonempty opens. The row support separation used here is an identity before specialization for all projected third vectors, so no cluster-specific third decomposition needs to be imposed simultaneously. All high targets are pure ordinary. This proves (5) by the actual tangent lifting/grid argument.

The explicit format (A,B,C)=(10,5,24), R=33,m=6,j=2,q=3,K=4,D=2,H0=1,e=4,G=14, v=2,d=5,r=4,p=1,n=8 passes (5) but fails (4)'s v*r<=M=7, and the old unsplit star needs four donors though only three exist. A three-target example (64,7,162) also passes (5) with p=1. The gates are sufficient; we do not conclude that every remaining format has enough kernel-tag coordinates. Regression for genuine separation and raw factor ranks is in tagged_check.py. The local pair-factor tests and G41C are fixed dependencies.

## 6. Structural obstruction to removing nonincidence by the same split pencil

The nonincidence condition in §1 is not a cosmetic assumption. If a fractional source itself is represented as one of the shared covariant full receivers, one active common coordinate a has the property that every own radial product annihilated by its pencil has y_{i,a}=0 except possibly at the unique slope where its first factor annihilates that common output column. With distinct projective slopes there is at most one such label, and if Y spans B there is exactly one. Hence every kernel vector of this source has zero coefficient at that label. For a partial receiver using the common diagonal pencil in the same active coordinate, every derivative vector projected to coordinate a is then zero, and the pure ordinary component in coordinate a is supported only at the exceptional label. In particular the projected rank on all third columns in coordinate a is at most one, so a private rank K*lambda with lambda>=2 cannot be obtained there. In type A the common active coordinate b gives the same obstruction. This is an obstruction to the aligned covariant pencil proof, NOT an H3 counterexample or a generic rank obstruction. It explains why intersecting rank opens on the restricted pencil family when those groups are also fractional donors would be unjustified. A different treatment of shared full-receiver/source incidences is needed.
