# RECT-H3: simultaneous normal restrictions and a fixed-pair rank-stratum bound

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Status M: two necessary inequalities and an all-c high-aspect noncontainment cutoff, proved below. C: exact arithmetic and local rank-k tangent quotient regression. O: unrestricted H3. No full new H3 closure, Lean, official submission or independent external audit.

## 1. Definitions and genericity

Work over C, with 4<=a<=b<c<(a-1)(b-1), L=a+b-2, r=ceil(abc/(L+c)), E=ab-r, h=r-c>0. The official conclusion asks for r actual triple tangents spanning the tensor space, with factor coordinates in {0,...,2abc}. A full complex Jacobian minor has degree at most 2abc, so repeated scalar interpolation yields that grid once full rank is proved.

For general pair data (x_i,y_i) and independent general h by r Gale matrix Gamma, a defect is a nonzero tuple F=(F_i) of bilinear forms with Gamma F=0, F_i(x_j,y_j)=0 for every i,j, and x_i^t F_i=F_i y_i=0. Gamma represents relations among the third vectors. Put P=span F_i, p=dim P<=min(c,E), k=rank F_i, A=a-k, B=b-k, m=k(a+b-k). Let pi_i be restriction to the two kernels of F_i and t=dim pi_i(P). The noncontained branch means P is not contained in rank<=k. Thus p>=2, 1<=k<a, 0<=t<=min(p-1,AB-1). The generic projectivized kernel over the maximal-rank open is an irreducible bundle over an irreducible base; all these ranks at individual labels are uniform by permutation symmetry. It also implies that every p-subset of labels is a basis of P (some p-subset is independent, and equivariance makes each fixed subset generically independent).

For every fixed label l, the x_i with i!=l span the first axis and the y_i with i!=l span the second, because r-1>=b. Hence their images modulo the left/right kernels of F_l span k-dimensional quotients. Some k of them form a basis in each quotient; symmetry fixing l implies **each** specified k-subset is generically independent in either quotient. Consequently for any j<=k anchors not including l, the selected rows and columns of F_l are independent. For an anchor i itself, the intersection of its left kernel with the span of the j anchor first vectors is exactly its own line, by independence of the other j-1 vectors modulo the left kernel. This is a statement on the dominating generic bundle, not an assumption about arbitrary subspaces.

The previous fixed paper normal-rank-stratified-cutoff/PROOF.md, commit 8ec9a10e5ab442232d28fcf1647feed04910bb53, blob 9119e1f9d149d5c8f1d0826f37dc9fce91676692, proves the single-normal zero-fiber codimension Q and the projective bilinear base-locus bound D(t). In detail,
Q=m-max[k^2+u(b-u)+w(a-w)-uw], over 0<=u<=min(k,B), 0<=w<=min(k,A), u+w<=k.
It follows by block rank elimination; if A+B<k then Q=AB, otherwise
Q=min_{max(0,k-B)<=w<=min(A,k)}[kA+w(b-a-k)+w^2].
Every fixed normal-block fiber has dimension at most m-Q (specialize scalar multiples of its normal value to zero in the rank variety); inverse image of a t-plane has dimension at most m-(Q-t)_+.
For t independent bilinear forms on A by B with nonempty common projective zero locus, its codimension is at least
D(t)=min{i+j:0<=i<A,0<=j<B,iB+jA-ij>=t}.
Proof: project a component onto the first factor, choose A-i independent first vectors and B-j independent fiber vectors for each; their independent products are all annihilated by the t forms. Set D(0)=0. For A<=B this equals ceil(t/B) for t<=(A-1)B and A-1+t-(A-1)B otherwise: for a fixed i+j the surviving product (A-i)(B-j) is concave in i, so its minimum is at an endpoint, attained by exhausting the first axis before the second.

## 2. Joint normal-fiber lemma (new)

Fix j<=k anchors, their rank-k matrices F_i, their own nonzero pairs x_i,y_i and t-dimensional normal spaces T_i=pi_i(P) annihilating each own pair. Suppose the anchor vectors are independently positioned as in §1. Let G have rank k, independent j selected rows G(x_i,-) and independent j selected columns G(-,y_i), and satisfy pi_i(G) in T_i for all anchors.

Then the dimension of this joint locus of G is at most

m - j max(1,A+B-1-t).                                      (J)

Proof: use the j independent x_i as the first j basis vectors. Choose those j rows of G first. The restriction of T_i to x_i times the right kernel has image dimension d_i<=min(t,B-1), since its forms vanish at (x_i,y_i). The i-th row has at most b-(B-d_i) dimensions, independently for the j rows. Choose the k-dimensional row space S containing the chosen j independent rows; this costs (k-j)(b-k) dimensions. The remaining a-j rows have (a-j)k parameters in S. On the open where the chosen columns of G are independent, evaluation on the j vectors y_i gives j independent linear functionals on S, so mapping these remaining rows to the j selected columns on the complement of the anchor row span is surjective.

Once the i-th chosen row is fixed, its possible normal blocks in T_i have affine dimension at most t-d_i. The i-th selected column restricted to the left kernel has A-1 remaining independent coordinates after fixing all selected rows: indeed the projection of that kernel onto the row complement has dimension A-1 by the own-line intersection from §1. Thus this column imposes at least (A-1-t+d_i)_+ additional independent linear conditions on the remaining rows. Across i these column conditions are independent by the preceding surjection. The total saving at label i is at least

B-d_i+(A-1-t+d_i)_+ >= max(1,A+B-1-t).

The unrestricted row-space parametrization has jb+(k-j)(b-k)+(a-j)k=m parameters. Summation proves (J). This is a bound even when the chosen T_i are highly correlated. No addition of individual full-normal codimensions is claimed. The same coordinate argument gives the corresponding lower bound for the rank of the normal-quotient map on the tangent at any G satisfying the displayed rank/open conditions.

## 3. General multianchor incidence inequality (new)

Put V=p(m+c-p)-2rk, z=max(1,t), and

S(p,k,t)=max_{1<=j<=min(k,floor(p/(t+1)))}
  (p-j(t+1)) max((Q-t)_+, j max(1,A+B-1-t)).

A generic noncontained obstruction necessarily satisfies

V > (r-p)z + r D(t) + S(p,k,t).                            (I)

For each j, choose j anchor labels within a labelled basis of P. For each anchor choose t further basis labels whose normal images span its T_i; other anchor labels may be among them. These finite choices require no parameters. The union of all initial basis forms has at most j(t+1) members. Choose those matrices first, costing at most m each. At this stage all anchor normal planes are known. Choose the j anchor pairs now, imposing their kernels and all normal-plane zeros. This costs at most j(L-2k-D(t)) dimensions, exactly the same allowance as when those pairs are chosen last. For each remaining basis matrix, the normal restrictions to those fixed planes hold; §2 saves at least j max(1,A+B-1-t) dimensions and the old single-normal lemma saves (Q-t)_+. Use the maximum, not their sum. Thus the saving in the full labelled basis count is at least the term in S. On the dominating generic stratum, the required row/column independence is guaranteed by §1. It is legitimate to use it as an open restriction of the incidence.

For the r-p remaining forms, given P, rank k with normal rank t>=1 implies a local codimension at least t in P by the Schur-complement differential of the (k+1)-minors. If t=0, noncontainment implies at least one nonzero restricted minor and dimension at most p-1. Hence their coefficient choices cost <=(r-p)(p-z). For the nonanchor pairs the same cost L-2k-D(t) per pair applies. For Gamma the r-p dimensional relation space gives h(r-p) dimensions in place of hr. Divide out simultaneous scaling (one dimension). Subtract the base dimension rL+hr; the result is at most

V-(r-p)z-rD(t)-S(p,k,t)-1.

Dominance forces this nonnegative. For j=1 the Q term recovers the old inequality, including t=0. For other j the joint saving is rigorous, even without full transversality of the normal spaces. The scalar maximization uses the larger of the j=1 Q term and max(1,A+B-1-t) times the maximum of j(p-j(t+1)); the latter concave quadratic is evaluated at the clipped integer vertex.

## 4. Separate fixed-pair inequality (new in this packet, novelty vs all archival proofs not audited)

Let d_k=k(L-k)-r+1. For fixed general pairs, the affine stratum of rank-k matrices satisfying the own left/right kernels and every radial equation has dimension at most d_k. In fact for a fixed own pair the rank-k cone in (a-1) by (b-1) has dimension k(L-k). The other r-1 general pair evaluations cut this cone down by at least one dimension at each nonempty projective step: for each of finitely many components select one nonzero form on it, and general rank-one evaluation is not identically zero on that component. Iterating the generic dimension cut proves the bound (or the locus is empty). Equivalently, incidence with all r-1 other pairs gives the same generic-fiber bound. In particular d_k>=1 and r<=k(L-k).

Fix these generic pairs before choosing Gamma. Choose p independent labelled F_i at cost <=p d_k. For each remaining F_i, its choices lie both in its fixed-pair rank stratum and in the rank-k stratum of P with normal rank t. The latter has dimension <=p-z by the preceding argument. Therefore a necessary condition is

p d_k + (r-p) min(d_k,p-z) > hp.                            (F)

Again choose Gamma in h(r-p) dimensions and projectivize. This calculation is a separate incidence count; savings in (F) are NOT added to (I). In particular r d_k>hp is necessary. In applications one may also replace p-z in (F) by min(p-z,s) if an independently justified uniform bound s on dim(P intersect K_i) is available. No such bound is assumed here.

## 5. All-c high-aspect cutoff (new)

Theorem: if a>=10000 and b>=a^2, every generic noncontained obstruction, for **every** strict eligible c, satisfies

p > a+sqrt(a)/8.                                            (H)

Proof: put K=k(L-k); by §4 r<=K. Since r>=abc/(L+c), c<=c*=KL/(ab-K). From c>b and b>=a^2,
r/b>=a/(2+(a-2)/b)>=a/2-1/4,
whereas K/b<=k+a^2/(4b)<=k+1/4. Thus k>=(a-1)/2.

We claim a(m+c)/(rk)<=2+12/a. Replace r by f(c)=abc/(L+c). The numerator of (m+c)(L+c)/c is m+L+c+mL/c, a convex function of c; check the endpoints b and c*. At b the ratio is
(2+(a-2)/b)(1+(a-k)/b+1/k)
<= (2+1/a)(1+1/a+2/(a-1)) <=2+8/a.
At c* it is
(a/k)(1+2/(L-k)+L/(ab-K)).
Writing A=a-k, we have ab-K=A(b-k)+2k and L/(ab-K)<=1/A+2/(a-1). Also L-k>=b-1. The main expression a/k(1+1/A)=1/A+(a+1)/(a-A) is convex on [1,(a+1)/2]. Both endpoints are <=2+7/a. The extra term is at most (2a/(a-1))(2/(a^2-1)+2/(a-1))<=5/a for a>=10000. This proves the claim.

Suppose p<=a+sqrt(a)/8. If p<=a-6, the claim gives V<=0 and (I) is impossible. Otherwise p>=(999/1000)a. In all cases
V/r <= k[(2+12/a)p/a-2] <= sqrt(a)/4+12+3/(2sqrt(a)) < (2/5)sqrt(a).
For the second inequality if the bracket is negative V<0 already; otherwise use k<=a.

If t>=sqrt(a)/2, then (r-p)t>(49/100)r sqrt(a), since r>=ab/3 and p<=a+sqrt(a)/8. This contradicts (I). If t<sqrt(a)/2, put
j=min(k,floor(p/(2(t+1)))).
Here t+1<=(51/100)sqrt(a), j>=(19/20)sqrt(a) (subtract 1 for the floor and use k>=(a-1)/2), and p-j(t+1)>=p/2. Also
A+B-1-t>=b-a-1-sqrt(a)/2>=(999/1000)b.
Consequently
S >= (p/2) j (A+B-1-t) > (47/100) ab sqrt(a) >= (47/100) r sqrt(a).
This too contradicts (I). All cases covered, proving (H) without finite enumeration. This theorem excludes only the stated span ranks of the noncontained branch, not all H3 at high aspect; p can be much larger, including full c when permitted.

## 6. Dependencies, scope, and regression observations

Fixed previous research commit 8ec9a10e5ab442232d28fcf1647feed04910bb53, single-normal proof blob 9119e1f9d149d5c8f1d0826f37dc9fce91676692. Compare to main returned 80 commits. Current main snapshot observed at 570816ed9a796fb55e4d66cf7c90ddad578c5474. Read shared ledger blob 2a06778e8e3767c91e14a80a9ca995e69262f212, trace blob 5eb2e9f8bfc0d4aea0a3bca1c45e601f9fcc58cf, local-cuts-and-symmetric-long-axis/PROOF.md blob eba1514eade7c087128c2777a3523a8b0f460888, omitted-label-and-gale-displacement/GRASSMANN_NORMAL.md blob d4b33c98f5dbb7df2911b4164b514054f55d4a5e, first-layer-half-square-and-cut-lattices/CONTACT_SIZE.md blob 09dd95857bb374790c3e4191393f5611d0b172f0. Parallel trace reports all canonical positive budgets closed and contained branch eliminated; neither is used as an assumption in (I),(F),(H). H2 not modified or relied upon. The parent H3 official page and residual H3.R1.H2 exact quantifiers were read again: H1 proved, H2 open; PR #186426 merged Dec 11, 2026. Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://github.com/lefttosolve2/open-math-agents/pull/186426 ; Friedland https://arxiv.org/abs/0805.3777 ; Abo-Ottaviani-Peterson https://arxiv.org/abs/math/0607191 . No exhaustive novelty audit against all concurrent manuscripts.

Regression: exact integer optimization 84490 checks, closed D(t) checked against direct integer minimization; high-aspect endpoint/loss 1440 checks. On selected formats, columns are prior single-normal surviving (p,k,t), new multianchor surviving, fixed-pair surviving among prior, both surviving. p includes the possibility p=E; t includes zero. No extra old exclusions are applied.

| (a,b,c) | prior | multi | fixed | both |
|---|---:|---:|---:|---:|
| (5,6,7) | 35 | 34 | 20 | 20 |
| (8,8,9) | 89 | 88 | 80 | 79 |
| (10,10,11) | 199 | 194 | 179 | 174 |
| (20,30,31) | 3971 | 3922 | 3349 | 3312 |
| (10,50,75) | 9982 | 9910 | 5040 | 4980 |
| (20,20,300) | 329 | 328 | 62 | 62 |
| (50,100,150) | 239171 | 238387 | 153538 | 152847 |
| (100,100,101) | 178315 | 177809 | 169342 | 168873 |
| (20,200,300) | 342464 | 341779 | 151094 | 150570 |
| (60,100,4000) | 16328 | 16304 | 5861 | 5837 |
| (30,300,5000) | 95277 | 95101 | 87843 | 87754 |

Local finite-field GF1009 quotient tangent verification: 240 trials, all satisfy (J) rank bound, 96 attain equality. These are rank-k matrix tangent tests, not original H3 Jacobians. Scripts and logs accompany the packet; general proofs do not depend on them.

Ledger: M (I),(F),(H). C integer and local rank regressions. O: general high p and arbitrary noncontained configurations, uncovered negative routing, unrestricted H3. Next: improve the selection cost j(t+1) by controlling common generators of the normal images, or use contact ranks simultaneously with the actual fixed-pair rank locus. Do not add the two incidence savings without a new proof. No formal verification or official acceptance.
