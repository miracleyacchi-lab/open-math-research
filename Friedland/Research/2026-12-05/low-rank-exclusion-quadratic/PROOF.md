# Low-rank exclusion and uniform quadratic recovery in the rotating perfect band

2026-12-05 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. M: mathematical sufficient theorem, uniform recovery of the previous conditional perfect family. C: executed exact integer and finite-field audits. Lean P: new geometry not formalized. Original conjecture O. Start ledger ef17e0b235b1622e19a6ee813f20c688fd60122c; fixed source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read RESEARCH_WORKFLOW (31654a76c02d8d9d5108cc31f32268eb530e61c2), VERIFICATION (bcec3ec0a1c0ed584594f683baf2ca583a594cfb), previous rotating-quadratic-recovery (aa0652412c489fd5dc31d78db602c3058e2a0f7e), rotating-cells (664244aea4a5b00011d2e11ff915820ea9e0a265), exact-cross-rank (f4ba61852816aa12134ee2d2ab87d0b7b4514027), and latest many-cross-routing ledger entry. Uses the previously proved actual rotating baseline, GM-MDS complete-cross rank, common quotient (generic Dilworth truncation) and actual quadratic difference equations. No claim of priority over the literature or a full independent re-audit of all historical geometry.

## 1. Quadratic incidence lemma

Let S0,B0 be complex vector spaces, dim S0=k. Let W be a finite-dimensional space of tuples, with a linear map F -> G_F in B0* tensor S0* such that every nonzero F has rank G_F >= g, 1<=g<=min(k,dim B0). Suppose
 dim W <= g*k-g*(g-1)/2.                                            (I)
For a generic linear map v:S0->B0 the map
 F -> [u -> G_F(v(u),u)] in Sym^2(S0*)
is injective.

Proof: for fixed nonzero F of rank h, choose bases in which G_F pairs h coordinates. The map from v to the symmetric quadratic coefficients has rank hk-h(h-1)/2: the entries indexed by at least one of the h active right coordinates can be prescribed independently, and all other entries are zero. This formula is valid in characteristic zero (and the finite-field audits use odd primes). As h<=k the rank is nondecreasing in h. The incidence of [F] in P(W) with v satisfying the homogeneous quadratic identity on S0 has fibers in the v-space of codimension >=gk-g(g-1)/2. Its dimension is at most dim Hom(S0,B0)+dim W-1-gk+g(g-1)/2 < dim Hom(S0,B0) by (I). Thus a generic v avoids it. This proves an all-dimensional assertion, not one inferred from random sampling. In particular a minimum matrix rank g=3 suffices at dim W<=3k-3. W is a tuple space here: a bound on the rank of nonzero G alone would NOT suffice if a nonzero tuple were sent to zero.

## 2. Perfect band, notation, and statement

Take integers d>=2, s>=1, m>=3, q>=d. Put
 a=mq even, b=2d, c=a+b-2+s, D=ds, e=D-q, T=b+c-2, k=q-1.
Assume
 a>=b, q<D<=c-b, d(c-1-a)>=c-1, m e=T.                         (B)
Thus r=ad+q is the exact dimension-count integer (perfect): abc=r(a+b+c-2). The rotating baseline with ad points has generic normal dimension aD. Use q balanced groups of m physical rows, distinct row-pair indices within each group, as in the prior proof. All group witnesses can be considered for one representative group of m distinct pairs.

**New sufficient criterion.** Suppose there exist integers t,g satisfying
 1<=t<=m, 1<=g<=min(d,k,b-1),
 g t s<=min(q,c-4), t s<=c-a,                                  (2a)
 D-s ceil(td/m)>=q,                                           (2b)
 s t(d-g+1)>=b+q+2,                                          (2c)
 d [s m-(c-a)]_+ <= (m-1)q,                                  (2d)
 b+q-2<=g k-g(g-1)/2.                                        (2e)
Then the r-term tensor-sum map has a surjective actual differential. Hence grank_C(a,b,c)=r. This is a sufficient theorem in arbitrary parameters satisfying (B),(2), not a claim that every critical format or every perfect-band parameter satisfies them. No finite induction bases or probabilistic rank assumptions.

## 3. Actual common root spaces and a conservative incomplete-cross estimate

In the row-separated witness specialization of the previous rotating model, each row p of a group has forms
 F_p = sum_(j=1)^d beta_(p,j) tensor f_(p,j), f_(p,j) in L_(p,j).
Here beta_(p,j) lies in the dual of the 2D column block B_j, normalized so beta_(p,j)(y)=1 for common y=(1,...,1). The space L_(p,j) consists of polynomials of degree<c vanishing on the union of the 2d labels of the corresponding first-axis pair and the a labels of column block j; their intersection has two labels. Thus dim L=s. All nodes are generic and shared; the m rows in the group represent distinct pair indices. At the rotating model specialization the displayed row spaces are actual parametrized model spaces, and need not equal the true baseline kernel at that special shared-alpha frame. The previous rotating-cells exact-kernel open and cleared nonzero minor argument, recalled in Section 7, handle this distinction.

Let U_p=sum_j L_(p,j). The prior exact-cross theorem gives dim U_p=D, a direct sum, and for any subset I of j distinct rows, dim sum U_p=min(jD,c) under (B) (since D<=c-b and d(c-a)>=c). We also use the following elementary GM-MDS consequence for an INCOMPLETE subset of cells. If n_j of the cells in column j remain, their polynomial spaces together have rank at least
 min(c-4, sum_j min(s n_j,c-a)).                             (3)
Indeed choose up to s polynomials per cell using s-1 independent private auxiliary roots for each, as in the preceding exact-cross proof. Cap each column count by c-a, each row count by c-2d (automatic since D<=c-b), total by c-4. All GM-MDS inequalities hold: a sublist in one cell shares at most c-s original roots if it has at least two entries; different cells in one row share 2d, different cells in one column share a, and a sublist varying both indices contains two diagonal cells whose intersection has only four labels. Singleton degree-c-1 polynomials satisfy the condition exactly. The independent representatives are actual elements of the root spaces; auxiliary roots do not add tensor points. A nonzero polynomial minor in the common root parameters proves (3) simultaneously for the finite set of subsets in each format. We only use the conservative c-4 cutoff, not an unproved exact incomplete-cross formula.

## 4. Excluding low-rank tuples on a pure right restriction

Fix a generic q-dimensional right subspace S of C and K=ann(S) in C*. Write g_p=sum_j f_(p,j) (the value F_p(y,-)). The pure-right relation space R consists of tuples with
 g_p in K for every p, sum_p g_p=0.
Since the U_p are direct sums, the polynomial coefficient tuple and (g_p) are equivalent. Prior exact generic common quotient rank gives dim(U_p intersect K)=e, and dim sum_(p=1)^m (U_p intersect K)=min(me,c-q)=c-q. Indeed the partition-minimum formula for the original ranks min(jD,c) is min(me,c-q). Hence
 dim R = m e-(c-q)=b+q-2.                                    (4)
The space R is independent of the slopes of the beta lines.

Choose t distinct selected rows in every column block, cyclically: column j selects (tj+l) mod m, 0<=l<t. Every row occurs at most ceil(td/m) times. Specialize beta to (1,0) on selected cells and (0,1) elsewhere. Since the group has distinct pair indices, the other member of each pair (outside this group) can use a line independent from the chosen line. No incompatible local frame prescription is needed.

Claim: for every nonzero tuple in R, the rank of G|_(B x S), where G=sum_p F_p, is at least g. To prove it, any g selected-column polynomial sums belong to the sum of at most gt selected cell spaces, total dimension gts; they are independent as a direct sum because the cell/row/column/total caps in (3) hold by (2a),(B). Since q>=gts, generic restriction to S is injective on that direct sum (there are finitely many such choices). It follows that any g nonzero selected column outputs, read by the first coordinate of each B_j, are linearly independent in S*. If rank G|_(B x S)<g, there are at most g-1 such nonzero columns. At every other column, injectivity implies ALL t selected polynomials vanish individually.

Delete the selected cells in all but any at most g-1 exceptional columns (one can pad the exception set to exactly g-1). For each row p let r_p be its number of deleted cells and U'_p the sum of its remaining polynomial spaces. By directness in U_p, dim U'_p=D-s r_p>=q by (2b). For any subset I of j rows, the right side of the generic common quotient directness criterion is
 H_I = q+sum_(p in I)(dim U'_p-q)=q+j e-s sum_(p in I)r_p.
It is nondecreasing as rows are added. Since there are at least t(d-g+1) deleted cells overall, (2c) and me=T imply
 H_I<=q+m e-s t(d-g+1)<=c-4.
Write n_l for the number of surviving cells in column l within I, so sum n_l=dj-sum_I r_p. The other bound in (3) is
 sum_l min(s n_l,c-a)=jD-s sum_I r_p - O,
 O=sum_l [s n_l-(c-a)]_+ <= d[sj-(c-a)]_+.
For every 1<=j<=m,
 d[sj-(c-a)]_+ <= (j-1)q:
the difference of right and left is concave in real j, nonnegative at m by (2d), and nonnegative at 1 since s<=c-a. Therefore this rank lower bound is >=H_I. With the c-4 bound, (3) proves every common quotient cut. By Hall-Rado/common quotient directness all U'_p intersect K have independent sum for generic S, simultaneously for every possible exception set. The tuple in R with the specified vanishing cells must be zero. This proves the claim by contradiction. In particular the claim excludes nonzero tuples with G=0. No assumption of arbitrary independent row normals or of generic rank-one matrices replacing the shared polynomials is used.

## 5. Pure-right specialization, polarization, and lift

Choose a basis z,w_1,...,w_k of generic S. Let W0 be the subspace of R on which G(-,z)=0 (G(y,-)=0 already holds by the group sum). This is exactly the previous first-order residual for the pure-right tangent directions (0,w_i) with anchor (y,z). Since y and z are annihilated, the induced bilinear form on (B/<y>) x (S/<z>) has the same rank >=g for every nonzero tuple. By (4),(2e), dim W0<=gk-g(g-1)/2. Apply Section 1: a generic v:S/<z> -> B/<y>, represented by v_i, makes all polarized evaluations
 G(v_i,w_j)+G(v_j,w_i)
(including diagonal with a harmless factor 2) injective on W0.

Crucially we do NOT require dim W0=k at this special pure-right choice. It can be larger. Consider the mixed tangent subspace L_epsilon spanned by (epsilon v_i,w_i). On the full coefficient tuple space impose anchor equations F_p(y,z)=0, G(-,z)=G(y,-)=0; first-order equations epsilon F_p(v_i,z)+F_p(y,w_i)=0; and the normalized polar evaluations above (not multiplied by epsilon). At epsilon=0 the kernel is exactly W0 cut by all normalized polar evaluations, which is zero. Hence a full-column-rank minor persists at some nonzero epsilon. For epsilon!=0 these normalized evaluations are scalar multiples of the polar evaluations of L_epsilon. Rescaling the v_i absorbs epsilon. This supplies a nonempty rank-open set in the ORIGINAL common parameter space (roots, beta lines, actual anchor and tangent direction parameters); the nonempty open proof does not need a minimum-rank claim at every generic slope. In particular the pure-right specialization is only a witness for the augmented polynomial matrix.

Independently, the prior rotating-quadratic-recovery exact perfect-band deficiency theorem applies under (B): for generic mixed L the first-order kernel W(L) has dimension k=q-1. For clarity, its rotating tangent images for a subset of j distinct pairs have sum rank at least
 min(j d(s-1),c-1)+min(j(d-1),b-1).
For every proper subset this is >=j e+k: before saturation the difference equals (j-1)(q-d)+min(j(d-1),b-1)-(d-1)>=0, and after saturation it is T (j>=3) or T-1 (j=2), enough since e>k. The full subset spans T since m d(s-1)>=me=T. The generic common quotient of codimension k in this T-dimensional tangent space therefore has sum rank T-k by the partition minimum; all rows cut to dimension e. Hence W(L) has dimension me-(T-k)=k. This is a nonempty open in the same parameter space, proved by the moment-curve anchor witness; it is not an assertion that W0 at pure right already has that dimension.

Intersect the two nonempty opens. All polarization rows are injective on W(L) and dim W(L)=k. By the preceding basis-change lemma, a generic basis of L supplies k independent DIAGONAL evaluations G(v_i,w_i). Explicitly, diagonal evaluations over all vectors of L span the polarization functionals (characteristic zero); choose independent ones in succession and intersect their nonzero-minor open with the open of independent vectors of L. Thus rho(L)=k=q-1 for the whole stated parameter regime.

## 6. Actual group recovery, not artificial quadratic equations

Use one full anchor point (x=sum group e_p,y,z) and the other q-1 actual extra pairs (y+t' v_i,z+t' w_i) after the basis change. The first arms of all q extras apply in every row. Subtract anchor first equation from the i-th extra first equation and divide by t'. This equals
 F_p(v_i,z)+F_p(y,w_i)+t' F_p(v_i,w_i).
Summing these over the group, subtracting anchor second/third arm equations, and dividing by t' gives the genuine equation G(v_i,w_i)=0 for all nonzero t'. Taking t'->0 gives the first-order system with the diagonal quadratic rows just proved injective. A nonzero minor lifts to nonzero t'. No fictitious independent symmetric equations are used in the actual derivative; polarization was only the existence argument for a suitable basis.

For each group choose a witness separately. The rank-open sets are in the SAME polynomial parameter space of the shared actual extra y,z factors and baseline root and frame variables. With the one-hot extra first factors, no second/third extra arm crosses groups at the shared-alpha witness. Product of the nonzero group minors proves simultaneous injection. Since full rank is open we can also require the actual extra factor lines to be distinct. This handles the repeated-y obstruction at perfect budget.

## 7. Return to the unrestricted actual rotating baseline

The prior rotating-cells construction places two actual marked points in every cell of a 2D-by-2D row/column block grid. For generic frames the actual dual kernel is exactly the sum of the model pieces alpha_(t,j,l) tensor beta_(t,j,l) tensor L_(t,j), l=1,2. Third arms force these pieces; all column labels and all row-pair labels are roots by the other actual arms (nonzero frame coordinates and independent beta lines). Terms outside both blocks impose no additional cell equations. The normal dimension is aD. At the shared-alpha specialization used above this exact-kernel assertion need not hold, but injection of extras on the displayed model subspace gives a nonzero minor in the frame variables after denominators are cleared. Intersect its nonempty open with the exact-kernel open on the same actual factor parameter space. This proves full actual differential for r=ad+q. Dominance of the polynomial tensor-sum map and constructibility give generic rank <=r, while dimension counting gives >=r by perfectness. There is no assertion of equality of a special singular baseline kernel and the generic actual kernel.

## 8. Entire previously conditional perfect family

Let u>=0, d=20u+19, s=3, q=(3d-5)/2, m=(4d-1)/5, a=mq, b=2d, c=a+2d+1, r=ad+q. Then q is even, m odd>=15, a even, q>=d, D=3d and e=(3d+5)/2=q+5. We have m(D-2q)=5m=4d-1, so me=a+4d-1=b+c-2. D<=c-b=a+1, d(c-1-a)=2d^2>=c-1=(12d^2-3d+5)/10, and a>=b. Sorted critical b<=a<=c<=(b-1)(a-1), since a>=15d and d>=19. The integer r is perfect and none of b,a,c divides r: r mod a=q, r mod b=q, 0<q<min(a,b), and 3r=c(3d-5), so r/c=d-5/3 is not integral.

Take t=2,g=3. Conditions (2) are immediate by the following explicit inequalities:
- gts=18<=q (q>=26) and <=c-4; ts=6<=c-a=2d+1.
- ceil(td/m)=ceil(10d/(4d-1))=3 for d>=19; D-9>=q.
- st(d-g+1)=6(d-2); subtract b+q+2 to obtain (5d-23)/2>=0.
- If 3m<=2d+1, (2d) is trivial; otherwise (m-1)q-d(3m-(2d+1)) = d(2d+1)-q-me = (8d^2-22d+30)/10>0.
- (2e) is b+q-2<=3(q-1)-3, equivalent to d>=9.
Thus the theorem applies for EVERY u>=0, giving
 grank_C(2d,mq,mq+2d+1)=mq*d+q.
This is a mathematical proof of the previous conditional all-axis-nondivisible family, not a finite certificate for the first member or an extrapolation. Examples (b,a,c;r):
 (38,390,429;7436), (78,1736,1815;67760), (118,4042,4161;238564), (158,7308,7467;577448), (398,47064,47463;9366032).
This closes the uniform quadratic-independence obligation for this family and all parameters satisfying (B),(2). No claim of novelty relative to every other prior proof method or published result.

## 9. Executed verification and limitations

Exact Python/NumPy/Numba integer elimination, GF10007 and GF10009. First exploratory pure-right check: prior 11 balanced perfect formats and the first large family format on both primes all had pure-right first-order defect q-1 and full evaluation map to B x S. This suggested a strategy but was NOT used as a uniform premise.

The final proof audit verify_next.py uses actual shared root sets, not arbitrary independent spaces. Six distinct oriented perfect formats, both primes (12 group-prime tests):
 (a,d,s,m,q,t,g)=(48,7,6,3,16,1,2),(78,7,9,3,26,1,2),(60,11,5,3,20,1,3),(96,16,4,4,24,2,3),(124,9,8,4,31,1,2),(390,19,3,15,26,2,3).
For each one representative group: exact pure-right relation dimension b+q-2; EVERY g-column projected selected space test (3544 total); EVERY g-1 exception deletion test on relation coefficient kernel (738 total); all pass. These two finite rank checks certify the low-rank exclusion in the actual chosen relation model, not by enumerating all field tuples. The pure-right sparse-slope polar system is injective on W0 (276 total residual dimensions, transpose checked). Notably (96,32,130;r1560) has dim W0=24, greater than k=23, on both primes: the proof explicitly permits this. After generic rotating slopes and mixed directions all 12 have exact W dim k, full polarization, independent diagonals after a basis change, full actual noncoalesced group matrix and transpose. No retries. The (390,38,429) group has pure relation dimension62, W0=25, mixed W=25, final group rank465. No new whole-tensor dense Jacobian computed; the all-dimensional proof uses actual nonzero minor lifting and common-parameter group product. Group test success does not substitute for the proof.

conditions.py: 10,000 exact family checks; bounded scan 2<=d<=60,1<=s<=40 using divisors of 4d-4+s to enumerate the prior balanced perfect band, sorted critical and (B). 1349 eligible oriented tuples, 1061 satisfy at least one pair (t,g) in (2). This is the coverage of the new sufficient criterion within that specified arithmetic scan, not the fraction of the whole conjecture solved and not a new-literature-case count.

The new theorem still assumes even a,b, balanced groups and the wide-band conditions (B) and (2). In particular 288 scanned tuples fail (2); this means not certified by the theorem, not defective. For arbitrary dimensions further work is needed, including unbalanced extra groups, arbitrary root spaces, larger or nonseparable residuals, and geometric Lean formalization. No local lean/lake executable. No new Lean acceptance, official checker, or old-repository writes. Original conjecture remains open.

Sources: Friedland https://arxiv.org/abs/0805.3777 ; official formal target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; Left to Solve https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; Lovett GM-MDS https://doi.org/10.1137/20M1323345 ; Yildiz–Hassibi https://arxiv.org/abs/1803.03752 ; prior pinned repository proofs as above.
