# RECT-H3 G41 — subset-rank recycling, fractional pools, and split supported markers

2026-12-15 JST. Three arbitrary-parameter *sufficient* constructions extending the actual mixed two-plane scheme. Not an unrestricted H3 proof. The latest shared ledger and RECT-H3 proof trace at the start were `26d81b953b4338f6a0a278fa2eef146234360e7a` and `9a269a7759719f477ae6cf28c3b76520bc0814f4` (head f830120617402e3bd656e8cb9ec2096252f7d8c0); the parallel high-aspect/full-support Gale results are recorded there. This work does not reprove those bands.

## 0. Setup

Use A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1), R=ceil(ABC/(L+C))=sm+q, 0<q<s, counts M_h=m or m+1 (q high), K_h=2B-M_h, D_h=M_h-B. The first split may be either non-largest axis. Use G39 §0–1.2 for genuine two-plane quotient, divided-difference rows and full/partial normalization. For source h take full receiver set F_h not containing h, f_h=sum_{g in F_h}(K_g-2)<=D_h and d_h=D_h-f_h. For target g let S_g={h:g in F_h}, l_g=C-M_g-sum_{h in S_g}M_h. If l_g<=0 already finished. In §§1–3 each source still has at most one partial target p(h) outside F_h union {h}; T_g={h:p(h)=g}, d(g,h)=min(K_g,d_h+2). In §4 replace this restriction by many supported-marker receivers. Every proof is over characteristic zero; finite fields are regressions.

## 1. Exact subset rank (G41S)

Fix a source h, its partial target g, any subset I of n<=M_h labels, and a projected third quotient of length l>0. Then the genuine normalized partial tests (ordinary two rows plus projected derivative rows) at I alone have generic rank

    min(n*d(g,h), K_g*l).                               (1)

No change of the full normalization kernel of all M_h labels is made.

Proof: n=0 trivial. When clipped (d_h+2>=K_g) use G39's independent per-label vector evaluations and n generic projected third factors. If l>=n, likewise use d(g,h) independent rows per chosen label and independent projected third vectors. If D_h=0, the M_h=B middle vectors form a basis, so their two quotient images may be assigned arbitrarily on the selected n vectors; cyclic assignment of consecutive coordinate covectors gives (1) as in G38. Otherwise the only remaining case is l<n, d=d_h+2<K_g. In G39 §1.2's polynomial-bin proof use m'=min(n,ceil(K_g*l/d)) test indices, not M_h. If n*d<K_g*l the d complete consecutive bins have length n, leaving the untested tail; if n*d>=K_g*l use the overfull bin layout of length m', with the last bin shortened if necessary. The occupied widths, reservation of two ordinary bins, initial exponent bound B-f_h>=K_g+d_h-1, appended f_h full markers, ordered row scaling and d_h=0 two-bin case are exactly the same numerical inequalities in that proof: they depend on l,m',d,K_g, never on an equality m'=M_h. Here m'>=l because l<n and d<=K_g. Choose its polynomial determinant roots on m' labels of I, then choose all other slopes (including the M_h-n labels outside I) distinct and nonzero. The monic polynomials and the extracting kernel vectors are constructed from ALL M_h slopes, so the completed derivative formula is unchanged. The bin endpoint argument gives the exact rank on the selected indices. If more selected labels remain (overfull case), adding their tests cannot lower rank. The full-recipient pivots still use all actual labels. The specialization proves a nonzero minor on the unrestricted actual parameter space; by permutation it holds for any specified I. Finite intersection also gives any finite collection of such tests with independent third restrictions. This is not a claim of independent arbitrary row coefficients after fixing a source.

## 2. Complete reuse of unused label ordinary rows (G41A)

With one partial receiver per source, for g take a main donor j in T_g or no main. For each h in T_g other than j choose integer lambda_h>=0 and an integer n_h<=M_h with

    K_g*lambda_h <= n_h*d(g,h),  sum lambda_h<=l_g.

Take n_h=ceil(K_g*lambda_h/d(g,h)) minimally. Give n_h actual labels a private third chunk of length lambda_h. Place its other M_h-n_h projected third vectors freely in the complementary space of length l'=l_g-sum lambda_h. The new ordinary count is

    N'=R-M_g-sum_{h in S_g union T_g}M_h
          +sum_{h in T_g, h!=j}(M_h-n_h).               (2)

If l'=0 done. If no main require K_g*l'<=2N'. With j require

    M_j*d(g,j)+2N' >= K_g*l',
    M_j+N'-l'>=floor((K_g-1)/2)

when main rank alone is insufficient. Then H3 holds for all targets satisfying these gates. For no main the line gate follows from K_g*l'<=2N' (K_g>=2), as in G39.

Proof: (1) kills each private chunk using only its n_h chosen labels. The main test in the complementary quotient uses its full M_j labels. For proving the complementary test, every unused middle/first label of a different partial source may be chosen independently generically, even though its source's *private* rank test uses other labels of that same source (and all its middle parameters enter that private normalization). Indeed the private rank and complementary rank are separate open minor conditions with the fixed chunk specialization of third factors. The complementary rank depends on another source's quotient only if that source occurs in F_j. Then apply the G40 fixed-quotient all-W lemma to exactly those unused labels, which are free in the irreducible slope/vector label family with its quotient fixed. Every such quotient-only group satisfies G40's condition because there is a full edge into it. Groups not used as quotient data remain entirely free. The complement test is therefore nonempty open by G40's pair rank and line exclusion, using all N' labels in (2). To impose the private rank tests, intersect these opens on the common actual first/middle parameter space and separately specialized third chunks. The complements of the private labels are never counted as independent of a test involving *their own* normalized derivative rows; no private test is conditioned on before proving the complementary one. Each group is ultimately realized by all its rank-one labels; even a nongeneric third specialization proving one nonzero minor is removed at the final open intersection. G39's genuine lifting and integer grid apply.

For lambda_h=floor(M_h*d(g,h)/K_g), with a cap at the remaining quotient length, put r_h=(M_h*d(g,h)) mod K_g. If uncapped we recover exactly floor(r_h/d(g,h)) actual labels and twice as many ordinary rows. This is a strict improvement over spending all M_h labels even when the chunk does not use all its scalar rank. It is not a claim all remainders vanish.

## 3. Exact fractional pooling for independently rotatable donor subsets (G41B)

Fix a target g, K=K_g. In a set H of partial donors let a_h<=M_h be the selected label count (all M_h is allowed), c_h=a_h*d(g,h), lambda_h=floor(c_h/K), r_h=c_h mod K. Let H*= {h in H:r_h>0} be the fractional donors. If |H*|<=1, exact pooled rank below follows from separate private full chunks plus at most one partial remainder. Otherwise impose:

  (i) F_h intersect H*=empty for each h in H*;
  (ii) let D_shared be full recipients occurring in at least two F_h with h in H*. Require for every h in H*
       B >= 2*(K + sum_{f in F_h intersect D_shared} K_f).         (3)

In particular pairwise disjoint F_h avoiding H*, with B>=2K, suffice. Then the joint genuine normalized partial tests on the selected subsets of H have generic rank on any common third quotient of length l>0 equal to

    min(sum_{h in H} c_h, K*l).                           (4)

This exactly recovers all integer remainders within this pool, not just one overlapping coordinate. The inequality (3) is a new sufficient rotation gate, not automatic for every graph.

Proof. If sum lambda_h>=l, use disjoint entire chunks as in G39 and (1), capped to fill l. Otherwise give each donor its private lambda_h-dimensional space, leaving a shared space of length t=l-sum lambda_h. If r_h>0, use an abstract one additional direction for that donor. By (1) both the matrix on its private columns and its whole lambda_h+1 column blocks can attain ranks K*lambda_h and c_h simultaneously: the extra coordinate coefficients are free and projecting them away is surjective onto private third variables; both rank conditions are nonempty opens in the SAME unrestricted actual source/quotient/third parameters, so intersect. Do this for all fractional h. Eliminate the K*lambda_h private columns. The remaining r_h independent rows are covectors in the extra K-dimensional slot. The exact projection of the row span after elimination is a subspace R_h of dimension r_h. If r_h=0, no such extra slot is needed. All full/partial rows here are precisely G39's normalized rows; at r_h>0 there is no clipping (else c_h is divisible by K).

We next justify independent GL(K) movement of each R_h. Fix generic target quotient pair P_{g,1},P_{g,2} and shared full-recipient pencils. By (3) the stacked map from C^B to the direct sum of *both* target copies and *both* copies of each shared F_h quotient is surjective; this is a generic open of free realizable quotient maps. For any U_h in GL(K), choose an invertible map S_h on C^B lifting block diagonal (U_h,U_h,identity on shared copies) through this stacked surjection (split its kernel and use identity there). Transform ALL source middle vectors of h by S_h, so ker Y_h is unchanged. For each exclusive full recipient f in F_h transform its OWN middle vectors by S_h too, realizing P_{f,1} S_h^{-1}, P_{f,2} S_h^{-1} as its quotient pair. Thus every full projected divided-difference and ordinary row of that source is unchanged: P_{f,i}' S_h=P_{f,i} for exclusive f, and P_{f,i} S_h=P_{f,i} for shared f. Its full elimination kernel is unchanged. Its two target ordinary covectors and partial derivative covectors are rotated by U_h because P_{g,i} S_h=U_h P_{g,i}. Therefore R_h is rotated by U_h as well. No other rotating donor's middle factors are altered by such an exclusive quotient change, by (i), and its full quotient data are not altered since exclusives are disjoint. Shared quotients are fixed, as is g's quotient. Rotations can be independently performed. A transformed exclusive f may be a nonrotating donor, or a source of ordinary rows; its other local rank conditions can be imposed later by open intersection. Only the pool rank test is being proved at this specialization. If some quotient realizations were fixed by a donor, they remain genuine because the middle transformation acts simultaneously on every label in that group; no arbitrary alteration of an actual quotient without its labels has been made.

Choose each R_h after rotation to be the coordinate subspace of dimension r_h specified by the next r_h positions in a circular list of the K target coordinate covectors, continuing through all fractional donors. Each R_h uses distinct coordinates since r_h<K; the total counts per coordinate differ by at most one. Choose w_h in the shared t-dimensional third space in general linear position and put each donor's extra third coordinate coefficient kappa_i along w_h (its private coefficients unchanged). After private elimination the rows on shared slots are exactly R_h tensor w_h, no other coupling. For a coordinate covector e_j^*, if b_j donors select it, the row rank is min(b_j,t), because any <=t of their w_h are independent. Hence shared rank sum_j min(b_j,t)=min(sum r_h,K*t). Private rank K*sum lambda_h has already been eliminated. This is exactly (4). For at most one fractional donor the same argument requires no rotation, since its residual rank r_h is independent of its orientation. Rank tests for nontilted private chunks of donors with r_h=0 are nonempty opens and can be intersected with the pool construction. If they are quotient-only groups of a fractional donor, their actual labels are unconstrained by the pool rank beyond their quotient, so this use of open intersection is legitimate. The construction proves (4) as a nonzero minor in the unrestricted actual parameter family. In particular the temporarily chosen shared directions and chunk projections need not be the choices in the final generic configuration.

**Global gate G41B.** In §2 replace the one main donor j by any main pool H subset T_g satisfying (3),(i) for fractional donors, OR with at most one fractional donor. Other partial donors use the subset chunks of §2, so N' given by (2) with h not in H. Put P=sum_{h in H}M_h*d(g,h). Require P+2N'>=K_g*l' and when P<K_g*l' require sum_{h in H}M_h+N'-l'>=floor((K_g-1)/2). Without main pool use the §2 gate; if l'=0 no extra gate. By (4) pool rank is min(P,K_g*l'). The complementary ordinary pair argument is precisely §2 with all quotient-only groups occurring in union F_h, h in H, handled by G40. The rank-one exclusion uses all selected main-pool and ordinary labels in the complement: their general linear position and ordinary spanning subset tests are nonempty opens in the original complemented third and middle parameters (not in the temporarily specialized shared directions). For ordinary conditional steps fix generic pool parameters and pinned quotient-only data, then choose unused label realizations generically and intersect the independent full subset/line opens as in G40. Finally intersect all target opens and lift. The pool theorem is not an unrestricted graph feasibility result.

## 4. Multiple partial receivers from one sender by supported marker extraction (G41C)

This is a DIFFERENT sufficient architecture from §§1–3. For each h retain its full receiver set F_h and f_h<=D_h. Choose a set J_h of distinct marker labels in this source with j_h=|J_h|<=d_h, and assign each j in J_h to a receiver g(j) not h and not in F_h. Different markers of one source can be assigned to different partial receivers. In the first-factor perturbation take quadratic t_i^2 e1 for every full receiver, and a smaller component supported on the marker labels, equal to e1 of plane g(j) at marker j and zero for that receiver elsewhere. The following construction produces actual separated partial rows on EVERY unmarked evaluation label i.

First show the coordinate map w -> (w_j)_{j in J_h} from the full-normalization left kernel of w in ker Y_h at any i to C^{J_h} is onto generically. Full normalization has dimension d_h by G39. In its standard monic-marker specialization that kernel is the span of the unassigned d_h extracting vectors w_a. If H_0(T)=prod_i(T-t_i), P_a the retained/omitted monic moment polynomials of EVEN_FOUR, then by expanding the Lagrange polynomial H_0(T)/((T-t_i)H_0'(t_i)), its P_a coefficient is

    w_{a,i}=t_i^(M_h-1-a)/H_0'(t_i).

Indeed multiplying the claimed expansion by (T-t_i) telescopes using H_0(t_i)=0 (or do polynomial division). The matrix on any j_h selected distinct labels and j_h unassigned distinct exponents is a generalized Vandermonde times nonzero column scalars; its determinant is a nonzero polynomial (distinct permutation monomials). Thus the coordinate map is onto for generic slopes and the G39 full-pivot specialization. This proves a nonempty open for each i, then for all i by finite intersection. The ordinary quotient at the full receivers stays the genuine one. In particular for unmarked i choose w^(j) in the left kernel with w_k=delta_jk for k in J_h.

For unmarked i, its partial perturbation is zero. In the genuine divided-difference row with w=w^(j), the surviving partial component is precisely

    (1/(t_j-t_i)) P_{g(j),1}(y_j) tensor z_i.              (5)

All other marked components have coefficient zero; unmarked components have zero perturbation. Full components were eliminated by the actual normalized row operations; any ordinary full row multiples are subtracted with the real ordinary A arms. Divide by the nonzero scalar. Thus (5) proves multi-receiver separation without postulating independent rows at the same label or needing a common nongeneric decoupling of all quotient maps. At marked evaluation labels ignore the partial derivative rows; all ordinary rows remain. All constraints in (5) are exact in the same normalization limit as G39. Full sender elimination uses all labels (including markers).

Define u_g=number of markers from any source assigned to g. Impose u_g<=K_g (omit excess markers), and whenever l_g>0 and a source h has a marker assigned to g, require

    l_g<=M_h-j_h.                                       (6)

The unmarked third vectors of h then span the entire receiver third quotient generically. Each marker j yields the global covector P_{g,1}(y_j) annihilating the target map on that whole quotient. Across the u_g distinct markers these covectors are independent generically: u_g<=K_g<=B and their middle vectors are independent in the unrestricted actual parameters, with the target quotient free. Let K'=K_g-u_g. If K'=0 target done. The number of all exterior labels other than own and full incoming is n_g=R-M_g-sum_{h in S_g}M_h, and the u_g markers assigned to g are among them. Every such marker now has one remaining ordinary row, the projected P_{g,2}(y_j), while the other n_g-u_g labels have two ordinary rows. (Other markers assigned to DIFFERENT targets may be used as ordinary pairs here.)

For K'>0 put z=min(u_g,K'-1). The following target gates suffice:

    K'*l_g <= 2*n_g-u_g,
    n_g-l_g >= z+floor((K'-1-z)/2).                      (7)

If l_g<=0 target already finished. Conditions (6),(7) with source budgets are an explicit multi-destination graph gate.

Proof of (7): after the global covectors U have rank u_g, each assigned marker's other ordinary covector modulo U may be chosen freely in the remaining dimension K', before fixing generic quotient and marked data. Indeed the u_g selected middle vectors are independent and both quotient maps on them can be assigned independently; P_{g,1} images span U and the P_{g,2} images modulo U can be arbitrary. Target quotient realizability is an open; the rank conditions are nonempty opens in the unrestricted target pencil and marked parameters, hence intersect it. With generic marker third vectors their u_g single rows attain rank min(u_g,K'*l_g), by assigning coordinate covectors cyclically and independent third directions for each coordinate. The spanning in (6) uses unmarked third variables and is a separate open; no marker assigned to g enters an unmarked span used to impose its own source rectangle. The other exterior middle pairs are free conditional on the target and marked data; extraction/full pivot requirements are separate opens and do NOT fix their source quotient data for this target test (the rows (5) depend only on target quotient and the marked y_j). The projected target pencil on K' satisfies the free-ordinary pair condition of G38/G40 generically, since it is a quotient of a generic pencil with first map surjective and every nonzero projective combination of corank at most one. The same corank-one argument on every two-dimensional evaluation subspace suffices. Thus pairs cut two dimensions until zero or the common-line case. If K'=1, every surviving map is rank at most one.

For rank-one exclusion, any collection of remaining single/pair label covectors with total weight (one per assigned marker, two per other label) >=K' spans the quotient generically. To show this, select a subcollection of at most K' labels whose total weight >=K'. Include ALL u_g marked middle vectors and the selected ordinary pair middle vectors; their number <=u_g+K'=K_g<=B, so they can be independent and quotient images freely assigned (as above). Thus a surviving rank-one nonzero form can annihilate all rows on a set of labels of weight at most K'-1; its greatest possible size is at most z+floor((K'-1-z)/2). By (7) at least l_g of its third evaluations on remaining labels must vanish; general linear position of all exterior projected third vectors forces zero. Ordinary rank cuts and this line exclusion finish the target. The marker rank constructions and full/coordinate-extraction conditions are finite nonempty opens of the same actual parameter space, so intersect across all targets including when one source sends marks to multiple targets. The exact divided-difference identity lifts back to literal tangent rank, with integer-grid bridge as in G39. For K'=0 no ordinary argument needed. This proof does NOT assert (6) is necessary or that it holds for every H3 graph, and uses no packet/Gale upper-bound approximation.

## 5. The line gate is automatic for full-count main donors/pools (G41D)

This extension applies to G39/G40 and §§2–3 above, when every main donor contributes ALL its M_h labels in the complementary third quotient (the §3 global gate has exactly that property). It removes the separate line gate entirely. The initial marker proof and G40 still apply; no claim is made about a pool of arbitrarily small subsets as main donors, or about the different supported-marker architecture §4.

Write K=K_g, a_h=min(d_h,K-2) so the effective tests per label of a main donor are a_h+2. Let H be the main pool, N be the ordinary label number in the complement (including unused labels from §2), T=N+sum_{h in H}M_h, and l the remaining third dimension. Assume the sole scalar budget

    sum_{h in H} M_h*(a_h+2)+2N >= K*l.                  (8)

For H empty this is the usual pure ordinary case. For H nonempty we claim no nonzero rank-one map survives the complete complementary tests, WITHOUT assuming T-l>=floor((K-1)/2).

First we prove an enhanced subset-span property. For any t selected labels among these T labels, if either 2t>=K or some selected label belongs to main donor h with

    a_h+2t>=K,                                          (9)

then the union of their actual ordinary and selected main derivative covectors spans the target K-dimensional dual generically. The ordinary-only case is the previous span lemma. For (9), start with the j>=1 chosen labels of donor h. In the G39 full-marker specialization, take its partial perturbation t_i^2 e1 as in G37 §3 (use a new slope symbol to avoid confusing the count t). Choose a_h of its remaining d_h predecessors to map to independent target coordinate directions, the other ones to zero modulo ordinary. These fixed derivative directions are available at every selected label by the completed divided difference. The source has K_h=B-D_h consecutive initial retained exponents. On j<=ceil(K/2)<=K_h (mixed counts imply K_h>=K-1), their evaluations have rank j by Vandermonde. Assign the two ordinary quotient images of the initial coefficient vectors freely modulo the a_h directions, so that the union at j labels has rank min(K,a_h+2j). If j is larger, use a subset of ceil(K/2) ordinary labels. This uses only G39's exactly normalized full pivots; if d_h>K-2 we use just K-2 marker directions. It proves the rank minor with true quotient data by their generic freedom. The required span is then supplemented by the other t-j labels' ordinary pairs: those in groups whose quotient entered h's full normalization are freely selectable with that quotient fixed using G40 (any such group has a full incoming edge from h); the rest freely generic. The all-W ordinary pair lemma adds up to two dimensions until K is reached. Thus (9) holds as a nonempty open in the genuine unrestricted middle/first parameters. The other selected labels may belong to other donors in the main pool or to unused labels of a chunk donor; their own partial/chunk rank tests are NOT conditioned on in this proof. Finite intersection with those rank opens and all finitely many subset-span opens is valid. Third factors in the complementary quotient are in general linear position on another open, taken after the specialized minors proving pool rank have been lifted to unrestricted third parameters.

Set v=T-l. Since every counted test capacity per label is <=K, (8) implies v>=0 and the total capacity loss relative to K*T is

    Delta=sum_{h in H} M_h*(K-a_h-2)+N*(K-2) <= K*v.      (10)

If a nonzero rank-one map theta tensor alpha survived, at most l-1 of the T generic third vectors could be annihilated by alpha. Consequently there is a subset of v+1 labels at which ALL their ordinary and available main derivative covectors annihilate theta. Put t=v+1. If 2t>=K this is impossible by the ordinary spanning property. Otherwise 2v+2<=K-1.

If the subset contains a label of a main donor h, (9) excludes it unless a_h+2(v+1)<=K-1. This implies K-a_h-2>=2v+1. Since the full main donor count satisfies M_h>=B>=K, its SINGLE contribution to Delta is at least K*(2v+1)>K*v, contradicting (10). Therefore the subset contains only ordinary labels. But then N>=v+1 and

    Delta >= (v+1)*(K-2) > K*v

because K>2v+2. This is again a contradiction. This proves the rank-one exclusion directly from the dimension budget for arbitrary mixed counts.

Now start with the exact main subset/pool rank min(P,K*l) from G39/§3. If the remaining dimension is positive, it is at most 2N by (8). Ordinary pairs lower by two or remove a dimension-one space; if some stage has all evaluation images lines, its surviving maps have common image line. The just-proved rank-one exclusion forces the final kernel zero. Hence the scalar budget alone finishes the target: **all auxiliary line gates in §§2–3 (and the original G39A/G40A main-donor gates for B>=5) may be deleted.** This is a structural removal of a previous sufficient condition, not a finite arithmetic observation. It does not alter the supported-marker gate (7) nor prove arbitrary graph feasibility.

## 6. Reproducible applications and strict local extensions

### 6.1. Positive-derivative subset recycling in a negative format

Take (A,B,C)=(18,11,79), so sorted (a,b,c)=(11,18,79), s=9, L=27, R=148, E=50, L<E<f(2)=52. Indices 0,...,8 have M=[16,16,16,16,16,17,17,17,17]. Choose

    F=[{1},{6},{0},{7},{2},{3},{0},{5},{4}],
    p=[3,4,8,4,1,8,3,2,1].

All source budgets hold with d=[1,2,1,2,1,2,2,3,2]. At g=8 (K=5), both incoming partial donors h=2,5 have positive derivative dimension. l=62, N=98, c_2=48,c_5=68. Old G40 chunk-main options fail: main 5, private floor(48/5)=9 gives 5*53=265>68+196=264; main 2, private floor(68/5)=13 gives 5*49=245>48+196=244; both private leave length40 against 196 ordinary rows. New §2 uses 15 of the 16 labels of h=2 for its length-nine chunk (3 tests per label), reclaims its one unused label for TWO ordinary rows, and main 5 yields 68+198=266>=265. For each other target the fixed graph passes the old no-salvage gate; see explicit checked arithmetic in `applications.py`, plus genuine normalized ranks in `graph_check.log`. This proves this format by G41A, not a claim that no other old theorem covers it.

### 6.2. Unbounded local fractional-pool family

For every K>=9, take B=2K, target count 3K, three source counts 3K-1, and each source has one different exclusive full recipient of count 3K, none of these full recipients a pooled source. Thus D_h=K-1,f_h=K-2,d_h=1,c_h=3(3K-1)=9K-3. The three private quotient lengths are eight each; each remainder is K-3. Two shared third dimensions are filled: 3(K-3)>=2K. By §3 the actual pooled partial tests kill all 26K entries on quotient length 26. With just two private chunks and the remaining one exact main donor, the main would face length ten and could not fill 10K entries using 9K-3 rows; with all three private separate only 24 third directions are filled. This is an infinite LOCAL rank theorem rather than a family of complete H3 dimensions. It distinguishes exact aggregation from the previous own-chunk architecture; ordinary salvage can compensate in some situations, so no claim against every alternative new gate.

### 6.3. A genuine multiple-destination negative format

Take (A,B,C)=(14,27,172) (s=7,L=39,R=309,E=69, L<E<f(2)=76); M=[44,44,44,44,44,44,45]. Full sets F=[{1,2},{2,3},{3,4},{4,5},{5,6},{0,6},{0,1}]. The marked assignment per source, written target:count, is

    [{3:1},{0:1},{1:1},{2:1},{2:1,3:1},{4:2},{5:2}].

In particular source 4 has two distinct partial targets. Source remainders d=[1,1,1,1,2,2,2] equal the allocated marker counts. For target indices 0,...,6, the third lengths are [39,39,40,40,40,40,39], exterior counts [176,176,177,177,177,177,176], marker direction counts [1,1,2,2,2,2,0]. Each marker sender has at least 42 unmarked labels, so (6) holds. The remaining K' list is [9,9,8,8,8,8,9]. The first two target inequalities (7) are equalities 9*39=351=2*176-1, the four middle ones are 8*40=320<=352, the last is 9*39=351<=352. Line margins are positive from n_g-l_g>=136. Thus all targets satisfy G41C. This shape was outside the three tested G39B circular word patterns, not outside every existing mathematical result. The actual normalized marker rows of all seven targets give full rank in the finite-field regression. The small formats (6,7,15) and (8,9,53) also provide two genuine multi-target literal tangent witnesses; they are controls, not infinite generality.

## 7. Integer grid and scope

In every theorem, the actual tangent maximal minor is a nonzero polynomial with integer coefficients, total degree <=2ABC, so repeated univariate interpolation produces an integer point with every coordinate in {0,...,2ABC}; this is the official bounded witness. We inherit the actual row/degeneration identities and bin proof from the fixed G39/G38/EVEN_FOUR documents, and G40's conditional recovery. The arbitrary-parameter subset and pool rank statements eliminate two separate local losses; supported markers allow multiple partial receivers under (6),(7); §5 removes the independent line condition in the full-count main architectures. Graph feasibility for all strict formats, pooling without rotation gate (3), marker routing without (6), odd/odd axes, unrestricted negative budgets/noncontainment Gale, Lean/referee/official acceptance remain OPEN. No claim of disjointness from all other previous sufficient conditions or all-history priority.
