# RECT-H3 G43 — diagonal rectangular pooling and arbitrary-size coupled blocks

2026-12-15 JST. These are sufficient theorems with arbitrary integer parameters, extending G39–G42; not a complete H3 proof. Initial common ledger head: 18e655ad5d80e9a0d79c734b490066f14af15c30. Other branches include Fourier/residue and noncontained Gale work; no claim of disjointness from their covered formats.

## 0. Definitions and genuine row model

Take A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1), R=ceil(ABC/(L+C))=sm+q, 0<q<s. Either smaller axis can be A. The s two-plane groups have M_h=m or m+1, q high; K_h=2B-M_h>=2, D_h=M_h-B>=0. The target is the actual ABC-rank tangent witness for R labels (hence the integer-minor H3 bridge of G39). Group h has slopes t_i, middle columns Y_h=(y_i), and third columns z_i. The quotient pencil at g consists of P_1,P_2:C^B -> C^{K_g} whose concatenation annihilates the M_g radial products. Own third columns vanish in the order-zero conormal.

Use G39 full receiver sets F_h, with cost f_h=sum_{f in F_h}(K_f-2)<=D_h, and one partial target p(h) different from h and all F_h. Put d_h=D_h-f_h. G39 §1.1 gives the genuine full-normalized first derivatives and two ordinary rows per exterior label. For the partial receiver, for each label i, their vector components are P_1 y_i, P_2 y_i, and the normalized combinations of the completed divided differences
     
    sum_{j!=i} w_j (P_1 y_j*(v_{j,1}-v_{i,1})
                       +P_2 y_j*(v_{j,2}-v_{i,2}))/(t_j-t_i)

with w in ker Y_h, restricted to the left kernel of the full-receiver columns modulo the ordinary rows. The missing diagonal term is an ordinary row combination. Tensor all of these with z_i in the appropriate third quotient. The full-recipient pivot conditions and actual limiting row operations are as in G39. G41S, G40 and G41D give selected rank, quotient-only ordinary recovery and the automatic line exclusion for a full-count main pool. G42A gave torus pooling at square targets m=B. We extend the local rank construction to a common-kernel diagonal pencil even when K_g<B.

## 1. G43A: exact single-source selected rank at a fixed-type diagonal rectangular pencil

Write K=K_g, J=B-K. Work on the irreducible parameter family with

    P_1=[I_K 0], P_2=[diag(alpha_1,...,alpha_K) 0].

Here alpha is variable; no individual numerical eigenvalues are prescribed. For distinct nonzero alpha this quotient is genuine: use target radial products with y=e_i, slope -1/alpha_i for 1<=i<=K and two distinct slopes with y=e_i for each K<i<=B. Their 2B-K independent products span the kernel, and their middle columns span B. This diagonal family need not be dense among rectangular pencils; it is enough to demonstrate a nonzero minor on it.

For one source h and a specified subset of n<=M_h labels, third dimension l>0, put d*=min(d_h+2,K). The actual two ordinary plus full-normalized derivative rows have generic rank

    min(n*d*, K*l).                                         (1)

The full receiver quotient maps here are freely variable, independently of this target and the source. A restricted version for shared full receivers is proved below. The rank upper bound is by the number of tests and columns. We prove the lower bound using the G39/G41S interpolation proof, with a new allocation of the ordinary bins.

If K=2 only the ordinary rows matter. If d_h=0, select middle images at n labels with two consecutive cyclic nonzero coordinates, each of which can be separated by the two diagonal pencil rows since the two eigenvalues differ. Cycle through 2n slots, grouping each pair of consecutive slots as one label. The coordinate occurrence counts differ by at most one. Generic projected z's give exactly min(2n,K*l) rank. This ordinary rank is an open separately from the full-normalization pivot opens. For d_h>=1 and d_h+2>=K, use the monic marker construction of G39: map K-2 remaining marker predecessors by P_1 to distinct coordinates, and map the constant coefficient to the sum of the other two coordinate vectors. P_2 acting on this sum separates the ordinary directions. Use partial perturbation t_i^2 e1. The derivative predecessor vectors and the two ordinary directions are independent at every label. The same proof with a=min(d_h,K-2) predecessor coordinates works for l>=n (use two new coordinates besides those a). The ordinary image may also have derivative-coordinate terms; the two new coordinates give the needed pivots. Generic independent third vectors or generic spans of all n third vectors prove (1). Full-marker predecessors are separate as in G39. In these cases there are B-D_h=K_h>=K-1 initial retained coefficients.

For the remaining case d=d_h+2<K, d>=3 and l<n, set u_0=min(n,ceil(K*l/d)), q_0=floor(u_0/l), v=u_0 mod l. Then u_0>l. For underfull n*d<K*l take d complete bins of length u_0=n in the linear layout of K columns of length l, with a possible untested tail. For overfull take consecutive bins of length u_0, the last possibly shortened, padding with empty bins to d. In the overfull balanced case v=0 or q_0>=ceil(K/d), use d positive whole-column bins of width <=q_0 instead, as in EVEN_FOUR. Each bin is assigned a scalar polynomial test supported in its incident target coordinates, of degree strictly below its width.

**New ordinary-bin choice.** In a balanced layout take any two bins. In a cut layout choose the FIRST and THIRD nonempty bins as the ordinary ones, instead of choosing arbitrary two complete bins. They have disjoint coordinate supports: the intervening second complete bin contains at least l slots. In the overfull cut case v>0, l>=2, K>=4, Kl>=8 and ceil(Kl/d)<=floor(Kl/2), so at least two bins are complete. There are at least three nonempty bins in the nonbalanced case by EVEN_FOUR: q_0<ceil(K/d), hence K>=d*q_0+1>=3*q_0+1, and Kl/u_0>(3*q_0+1)/(q_0+1)>=2. The underfull case has d complete bins. Let n_*,n_** be the widths of these ordinary bins. The available non-full-marker retained budget is

    B-f_h=K+d_h+M_g-M_h >= K+d-3.

The total occupied bin widths are <=K+d-1 (at most one extra count per cut). The initial retained block e, after allocating the d_h derivative widths, therefore satisfies e>=n_*+n_**-2. If both widths >=2, this implies e>=max(n_*,n_**) and e>=2. Each complete bin has width >=2. The only remaining case is an overfull cut whose third bin is the last and has width 1. If d>=4, only three bins are nonempty and the total widths are <=K+2, so e>=n_*+1+d-5>=n_*. If d=3, a strictly internal second cut in the last column would imply 2u_0>(K-1)l. With u_0<= (Kl+2)/3 this implies (K-3)l<4. The only possibilities K>=4 and l>=2 are (K,l)=(4,2),(4,3); directly 2ceil(Kl/3)<=(K-1)l there. Thus the last bin starts on a column boundary, there is at most one cut through a column, and e>=n_*+n_**-1>=n_*. In the balanced case the total widths are K, so e>=n_*+n_**+d_h-1. This proves the needed initial-block bound in every case.

Now implement the polynomials on the prescribed diagonal pencil. Put alpha=0 on the first ordinary support and alpha=1 on the third (use the two chosen supports in the balanced case; other eigenvalues arbitrary). If the desired ordinary polynomials are U,V, use P_1 images of the initial monic coefficients giving U+V, so the two ordinary rows after an invertible row combination give U,V. Their degrees fit the initial block. This specialization of alpha is only an algebraic rank witness; the nonzero minor persists at distinct nonzero alpha. In particular it does not claim that the repeated-eigenvalue pencil is a realizable generic quotient.

Use exactly the G39/G41S expansion of the retained exponent sequence: initial e coefficients, derivative blocks sorted by decreasing widths, each followed by a marker, then f_h full markers each with its unique retained predecessor. Empty partial blocks can be retained as empty marker blocks. The full perturbations are quadratic. For the partial component take the monomial perturbation t_i^u e1, u=1+max partial derivative width, and scale the P_1 images of derivative block j by epsilon^(d_h-j+1) in the G39 order. The extraction formula from EVEN_FOUR §2 shows that the scaled derivative rows tend to the specified bin polynomials, with no contribution of the initial block; earlier derivative blocks disappear; later blocks and the appended full predecessors do not enter. The P_2 images of derivative blocks are now diagonal multiples of P_1, rather than zero, but both ordinary rows see all those blocks multiplied by positive powers of epsilon, so neither ordinary limit is affected. Assign P_1 images of appended full predecessor coefficients to zero in the partial target (they can be perturbed after the nonzero test); the full recipient maps independently send their own marker predecessors to distinct coordinates and make their ordinary directions independent as in G39 §1.1.

For clarity, these assignments can first be made to abstract coefficient vectors: the actual middle columns are Y=(sum_s b_s P_s(t_i)) with P_s the pinned monic interpolation basis and b_s independent retained coefficient vectors in C^B. Arbitrary P_1 images, even initially of low rank, are obtained by a specialization of b_s; the bin minors are polynomial in them after the described row scales. Perturb in the coefficient space to ensure invertibility of (b_s). The G39 formal marker kernel is then the actual kernel. The full quotient assignments are on this coefficient basis, and their completed divided differences depend only on the marker identity. This justifies using prescribed P_1 images, not treating the two fixed pencil maps as independent.

Choose the determinant roots and third nullvectors of EVEN_FOUR §3 (G41S uses only the selected u_0 labels with these roots; all M_h slopes enter the monic basis). The polynomial-module endpoint induction there is unchanged because it uses only the bin widths, supports and leading/constant positions. In the underfull case the remaining tail determines the kernel with the exact coordinate support and dimension Kl-n*d, as in G39/G41S's cited extension. Thus rank is min(n*d,Kl). This proves (1) by a nonzero minor on the diagonal family.

## 2. G43B: rectangular fractional pooling with shared full receivers

Let H be any set of sources with one partial target g, and choose n_h of their labels. Put c_h=n_h*min(d_h+2,K), lambda_h=floor(c_h/K), r_h=c_h mod K. Then the generic combined genuine selected rank is

    min(sum_h c_h, K*l)                                      (2)

under the following sufficient conditions. Let H*={h:r_h>0}. Require

    F_h intersect H* = empty                       for h in H*.

Call a full recipient shared if it belongs to at least two F_h, h in H*. For each h in H* that uses at least one shared full recipient, require

    B-K >= 2 + sum_{f in F_h shared}(K_f-2).                 (3)

No such dimension condition is required for a source without shared full recipients. There is no restriction on the total union cost of all shared recipients, and no global tag coloring is needed. In particular, if there are no full edges, (2) is unconditional for these mixed counts and any B>=K. K=2 is ordinary-only and needs no rotation. If all private lengths already fill l, use the unrestricted G41S on shorter private spaces; the proof below treats the nontrivial residual pool.

### 2.1. A common irreducible family for the shared quotients

Let J=B-K. Restrict each shared full pencil to factor through the LAST J middle coordinates, independently generic there. Its K_f<=J by (3). These pencils are realizable on a nonempty open: realize the pencil on C^J by the G38 quotient-openness proof (square simple-spectrum argument if J=K_f); supplement with two radial products with different slopes for each of the first K middle axes. This gives 2B-K_f independent radial products. Exclusive full recipient quotients are unrestricted. No fractional donor is a full recipient of another fractional donor, so the source variables and these quotient variables can be chosen independently for the H* rank tests. Target g is not a full recipient of any h in H*. All shared quotient restrictions are on the SAME parameter family and remain in effect during the individual rank tests.

For a particular h let f_sh be its shared full cost. By (3), choose f_sh separate extra coordinate tags and two common extra axes in C^J. Each shared full recipient's first/second maps annihilate the active K axes and, modulo its two common output coordinates, send its assigned tags by P_1 to distinct directions and other tags to zero. On the two common axes make the P_1/P_2 ordinary projections independent whenever both common coefficients of y_i are nonzero (e.g. diagonal weights 1,2). The tags use f_sh positions. Tags may be reused in the proof of another donor's rank test; we subsequently intersect opens, not these specializations.

In the monic proof of §1 put the f_sh specific full-marker predecessors on their assigned tags. Put all other predecessor coefficients outside the shared tags and common axes. Place the two common-axis components in the initial retained block e>=2, with one nonzero constant and one sufficiently small nonzero linear coefficient so both common components of y_i are nonzero at all chosen slopes (or use two independent constant/linear polynomials without any zero among the slopes). Each full quadratic marker then maps to its tag direction modulo the ordinary columns; the shared full marker tests have exactly the desired independent pivots. Exclusive full pencils can be assigned freely on the retained coefficient basis, as in G39. The restriction to the extra axes leaves the active-coordinate P_1 projections of every untagged coefficient free; the tag predecessors may be taken zero on the active K coordinates as in §1. There are B-f_sh-2 remaining free extra/active dimensions and exactly that many remaining coefficient vectors after reserving the tag and common coefficient positions, so full basis can be imposed by perturbing the projections within these allowed subspaces. One may combine the common-axis coefficients with active projections of the same initial vectors. The shared full pivot property, the bin rank and nonzero common evaluations all hold on nonempty open sets of the allowed coefficient family. The exclusive assignments made on the formal coefficient basis maintain their full pivot identity after this perturbation. Thus the proof of (1) holds with the shared quotient restriction. In the clipped or l>=n case use the same tags and the two initial coefficients (K>=3 implies B-D_h>=2). In the ordinary-only d_h=0 case prove the ordinary rank on free source middle variables and the full pivots separately using those initial coefficients and tags; the two opens intersect. For K=2 ordinary suffices irrespective of other full-pivot choices.

This shows (1) on a nonempty open of the specified common irreducible family for each fractional source, for every needed projected third dimension. The shared pencils were specialized differently for different proofs but vary in the same irreducible affine pencil parameters. Nonempty open intersection therefore supplies all these conditions simultaneously. It is NOT necessary to find a simultaneous allocation of tags for the union of their full sets.

### 2.2. Residual subspaces and torus degeneration

Assume sum lambda_h<l. Give each fractional source lambda_h private third coordinates and one extra scalar coordinate, with all labels' coefficients generic there. The rank of its private matrix A_h is K*lambda_h and rank of [A_h B_h] is c_h by (1) with the allowed shared restrictions. Its residual space V_h={w B_h:w A_h=0} has dimension r_h. Every prescribed r_h-coordinate restriction of V_h is generically invertible: some is invertible by the rank, and permutations of the first K axes and alpha are automorphisms of this family (the shared pencils vanish on those axes, exclusive pencils transform freely). As in G42A, each such condition is a nonempty open, so all needed conditions intersect even though alpha and the shared quotients are common data.

Choose consecutive cyclic coordinate sets I_h of size r_h, so every coordinate occurs either floor(sum r_h/K) or ceil(sum r_h/K) times. Let S_h(tau) be diagonal, 1 on I_h and on the extra J axes, tau on remaining active axes. Replace source Y_h by S_h Y_h; its kernel is unchanged. Shared full maps satisfy P_f S_h=P_f. For every exclusive full receiver of h replace its two maps by P_f S_h^{-1} (equivalently transform its own middle-factor labels by S_h). These receivers cannot belong to H* and their sets do not intersect another fractional donor's exclusive sets. Consequently all full normalizations for fractional sources are unchanged, while at g their ordinary and partial derivative vectors transform by the same active diagonal S_h|_K. Their residual spaces become S_h|_K V_h. Normalize on I_h and let tau tend to zero, giving the individual coordinate vectors there.

Place each extra scalar coordinate along a generic independent shared direction w_h in the t=l-sum lambda_h remaining third coordinates (general linear position, not necessarily all mutually independent if there are more than t). The residual rank at the coordinate limit is sum_k min(b_k,t)=min(sum r_h,K*t), where b_k are balanced incidences. Private ranks add K*sum lambda_h for the fractional sources' chunks. Nonzero limiting minor gives a finite nonzero tau with that rank. Nonfractional sources are placed entirely in their own private chunks. Their ranks are separately nonempty open by unrestricted G41S, even if their middle variables were used as full-recipient data in the fractional test. For this last intersection return to the unrestricted raw quotient/label space with fixed disjoint third chunks: the fractional test has proved nonempty rank there, and it is unaffected by the third vectors of private-only sources. No conditional rank assertion on a nonfractional source with fixed full-receiver data is needed. Add those private ranks. This proves (2).

### 2.3. Global use

In G39/G41's graph gate, replace the main pooled rank step by (2) whenever the fractional donors satisfy (3) and the nonincidence condition. Other private chunk tests and unused-label recovery remain G41A/G40. For all full-count main donors, G41D removes the separate line condition. The graph therefore succeeds whenever the corresponding scalar capacities suffice at each target. Proving that such graphs always exist, or treating arbitrary incidences outside these conditions, remains open. This is an actual rank gate, not a count of assumed independent formal constraints.

## 3. G43C: general rectangular stars and unbounded negative layers (m>B)

For m>=B put M=m+1, K=2B-m, k=K-1, j=s-q. Assume K>=3. High targets need only the ordinary gate

    k*(C-M)<=2*(R-M).

Define Delta=max(0,K*(C-m)-2*(R-m)), G=M*min(M-B,K-2), H=ceil(Delta/G). If

    j*H<=q,                                                  (4)

then H3 holds. Give each of the j low groups H distinct high donors with no overlap across targets. There are no full edges. Each low target gets the exact pool from (2), adding G41D ordinary completion on the other labels: the total capacity is 2*(R-m)+H*G>=K*(C-m). High groups are pure ordinary. Intersect all target opens on the fixed actual graph and lift G39's degeneration. This is the extension of G42B to all m>=B, where the low quotient may be genuinely rectangular.

### 3.1. Infinite negative family, with unbounded m-B and unbounded layer

For all integers k>=3, 1<=p<=k-2, set

    B=k+p+1, m=B+p, M=m+1=k+2p+2,
    T=k*(p+1), j=floor((T-1)/2), rho=T-2j in {1,2}.

For every integer s>=2*T^2, s=1 mod k, put

    A=2s, C=B+2*M*(s-1)/k, R=s*M-j.

These are all strict rectangular H3 formats. In fact A>B and C>L, since C-L=4*(p+1)*(s-1)/k>0; C<=B+6s and (A-1)(B-1)>=8s-(B-1) imply C<(A-1)(B-1) (s bound more than suffices). Let D0=k*(R*(L+C)-ABC). Direct expansion gives, for rho=2,

    D0=B*(4s-k^2*(p+1)+2kp+4k-4),
    k*(L+C)-D0=k*(k-2)*(p+1)*B;

for rho=1,

    D0=B*(2s-k^2*(p+1)+2kp+3k-2),
    k*(L+C)-D0=B*(k^2*(p+1)-2kp-k+2s-2).

Both quantities are strictly positive at the stated s, proving exactly R=ceil(ABC/(L+C)), q=s-j and m=B+p. Here the high target dimension is k, low K=k+1. The identity

    k*C=2R+(k-2)*M-rho

gives the high slack rho. The low deficit is C-(2p+3)-rho>0, and G=M*(p+1) because p<=k-2. Thus H<2s/T+2 (use C=B+2M*(s-1)/k and B<M*(p+1)). Since j<= (T-1)/2, jH<s-s/T+2j<=s-j=q, using s>=3jT. This proves (4).

To identify the negative layer, let E=AB-R=ks+j, f(t)=t(L-t+1), t=floor((k-1)/2). For k=2u even, t=u-1 and f(u)-E=u(u-1)+1 (use j=u(p+1)-1). For k=2u+1 odd, f(u+1)-E=s+(u+1)(B-2-u)-j>0 by the s bound. In both cases E-tL=(k-2t)s+j-t(B-2)>0 by that bound; hence f(t)<E<f(t+1) and E>tL. Moreover B<2K and m>B, so the square-pool gate of G42A and the old B>=2K rotation hypothesis do not apply. This proves an infinite family in genuinely rectangular quotients, with arbitrary k,p in the indicated range and unbounded negative t. We do not assert that no other archived method already covers members of this family.

## 4. G43D: split one high donor between two low square targets — arbitrary B

This section returns to m=B (low K=B, high M=B+1,D=1), where full edges have no budget and each high source has one derivative row per label. G42E used a fixed B=5 local certificate. We now prove the local statement for every B>=5 without any finite certificate.

### 4.1. Local block of dimension B by B

Let 1<=r<=floor((B+1)/2), r congruent to B mod 2, n=(B^2-r)/2, x=n-(2B+1)>=0. There are n ordinary labels, including a high source with M=B+1 labels, another low group's B labels with third factors a basis, and x arbitrary ordinary labels. For any specified subset I of r high labels, the ordinary rows have rank 2n=B^2-r, and adding their r genuine supported-marker derivative rows gives rank B^2, generically.

Proof. In the free square target pencil use P1=I, P2=T, the permutation of one odd B-cycle for B odd; for B even>=6 use a 3-cycle containing coordinate 1 and another odd cycle of length B-3. For a label with y=e_i its ordinary pair occupies i and its successor. Give cycle edges on the first cycle alternating multiplicities (B-r)/2,(B+r)/2,...,(B-r)/2; the cycle is odd so the first and last meet at coordinate 1 with sum B-r, all others with sum B. On the second cycle (if any) every edge multiplicity is B/2. There are exactly n label slots. Choose a shared source marker j0 outside I and put it on the edge from 1. Assign each of the r selected high labels to distinct slots NOT incident to 1; there are n-(B-r)>=r such slots. Fill the rest arbitrarily. Use n third vectors in general linear position (moment curve with distinct scalars), so the other low group's B third vectors are independent.

Perturb the shared source only at j0, in its target first plane coordinate e1. The one-dimensional kernel w of its B by (B+1) middle matrix has w_j0 nonzero on a nonempty open. The actual divided-difference row at every i in I is

    (w_j0/(t_j0-t_i)) * (P1 y_j0) tensor z_i.

Its vector direction is e1 in our specialization. The coordinate 1 then has B-r ordinary vectors and r more third vectors from distinct labels. Every other coordinate has B ordinary vectors. All B per coordinate are independent. This proves the separated matrix rank B^2. Strictly, the explicit coordinate assignment need not have source Y of full row rank or w_j0 nonzero; the matrix with the displayed nonzero scalar omitted is polynomial on the unrestricted raw variables. Its nonzero determinant makes it full rank generically, where Y has rank B and all kernel coefficients are nonzero and slopes distinct. Restoring nonzero scalar row factors gives the genuine rank. Similarly the freely chosen P2 permutation need not have simple spectrum but the nonzero rank minor intersects the realizable generic square-pencil open of G38. The ordinary rows are a subset of the independent B^2 rows. Imposing that the other low group's independent third factors equal any fixed basis is also harmless by common third-coordinate change. This proves the local claim for every B and every specified I, without a size-dependent finite check.

### 4.2. Global pair-split gate

Assume m=B, C>=2B, j=s-q>=2 and high ordinary gate (B-1)*(C-M)<=2*(R-M). Set Delta=max(0,B*(C-B)-2*(R-B)), H0=floor(Delta/M), e=Delta mod M. Take r the largest integer <=floor(M/2) congruent to B mod 2; n,x as above. For B>=5 one has r>=1 and x>=0. If

    1<=e<=r,
    j*H0+ceil(j/2)<=q,
    R-2B-(2H0+1)*M>=x,                                    (5)

then H3 holds for every such format.

Give each low group H0 distinct exclusive high donors. Pair the low groups; every pair receives one new common high donor and an unpaired low (if j odd) one new exclusive donor. There is enough supply by (5). For a fixed pair, split third space as U0+U1+W with both U dimensions B. Own low-group third bases lie in U0,U1. The shared high source's third vectors and x further exterior labels (chosen outside the pair, both sets of exclusive donors and the shared source, possible by (5)) lie in U0+U1, with two projections independent parameters. All other exterior labels lie in W. The two target quotients thus each contain one local B-block, with exactly the n ordinary labels of §4.1, and a W-block.

In W each target has all its H0 exclusive main donors and the other ordinary labels. Before splitting, the total capacity after these H0 donors is B(C-B)-e. The local block consumed 2n=B^2-r ordinary rows, so the W capacity is B(C-2B)+r-e >= B(C-2B). Consequently the W blocks are killed by G42A (or G43B without full edges) plus G41D. This includes W=0. Rows from a source sending derivatives to another pair are used only as ordinary rows here. These are true row tests. Their rank opens are individually nonempty on the common third specialization; no test assumes fixed generic ranks of a different target before proving its own.

By §4.1 the ordinary local blocks each leave exactly r residual dimensions. Choose disjoint r-subsets I0,I1 of the shared M high labels (2r<=M). Choose independently the one-axis perturbation to each target, as in the local lemma, and impose its nonzero selected rank on the shared raw variables. Intersect the two local and the W rank opens. For each target multiply the projected third component of a shared label outside its selected subset by tau, leaving other components unchanged. For tau nonzero the separate ordinary kernels do not change; W tests are untouched. The shared actual derivative rows now have combined two-block residual matrices with off-block entries tending to zero for rows I0,I1. The two r by r diagonal blocks are invertible. Thus the genuine *one* collection of 2r selected derivative rows has rank 2r for some nonzero tau. There is no duplication of the shared label's derivative between targets. The pair clears all its unknowns. An unpaired low is a single star with H0+1 donors, which clears its deficit by the same square pooling theorem. Every high target uses only ordinary rows.

Finally lift the pair-specific third specializations back to the common unrestricted raw space, where the respective nonzero minor opens intersect. Other low targets may be singular during a pair-specific specialization; they are not assumed cleared there. The final intersection includes all high ordinary tests, and the row system separates into individual low stars and coupled low pairs once high components are killed (the graph has no other derivative destinations). The G39 lifting/grid argument gives H3. This completes (5).

## 5. Scope and replay

G43A/B remove the large-middle rotation obstruction for all no-full-edge mixed even-plane configurations; for shared full edges they require the local extra-coordinate bound and nonincidence, not a global tag coloring. G43C is an arbitrary-dimensional star theorem and an analytical negative-layer family, not finite extrapolation. G43D proves an arbitrary-size coupled local block and a global paired sufficient gate. No assertion is made that all dimensions meet the graph gates, the general noncontained Gale problem is resolved, or that odd/odd cases follow. All mathematical proofs here use fixed earlier results cited in DEPENDENCIES.md; none assumes a finite regression as an unbounded proof input. No formal Lean kernel validation or independent referee audit has been done.
