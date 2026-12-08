# Marked-exponent compression with one unrestricted exceptional row (2026-12-08 JST)

Status M/C/O. Exact assigned target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, literal declaration blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread, both e parities and all original filters retained. Start ledger c0b88274d555273426d2532457e928050fbada38 (1,527,440 characters) retrieved; targeted historical overlap compared (one-star boundary-allocation-rank, linear-path-cycle, simultaneous polynomial allocation, quantitative gcd lifting, effective two-row completion and incomparable endpoint square). Linear-path-cycle proof blob 721ad0f9b152ca29deb23e39603ffab1d6f686f1 and effective divisibility in proof 04d21e83c8c60904e023d8acd800cc0afe7c3427 reread. Workflow/verification read. New combination: one completely unrestricted row, all remaining rows allowed variable polynomial descriptions and a selected set of free base-power exponents. Dependence on the number of free exponents rather than the total forest size in the determinant/cycle multiplier, and factor-aware one-star residual obstruction. No archive-wide independent reproof or world priority claim. Earlier full-source marked-rank, one-star integer-coefficient, and no-star simultaneous polynomial allocation bounds retained in their scopes.

## 1. Exact hypotheses and removal of polynomial poles

Let beta>=2 integer, g>=1 integer, x=beta^g, P,Q nonzero integer polynomials with P(0)=0,Q(0)>0,Q(z)>0 for all real z>0. Set d=max(1,deg P,deg Q). Let U be ANY nonempty finite rooted forest with r vertices, positive integer row multipliers m_v and positive labels f_v=m_v prod_child f_w-1 at the actual point. Suppose
 P(x)=C prod_v m_v, Q(x)=C prod_roots f_v,
 C a positive integer.
This is the inherited exact-cut setup for a genuine source forest when L=P(x)=Q(x)F(U); the algebraic theorem only needs these displayed identities.

Choose ANY one exceptional vertex s. No bound, factorization or description of m_s is assumed. For every other vertex choose a nonzero integer polynomial F_v, a positive integer d_v and h_v>=0 integer, satisfying
 m_v=F_v(x) beta^h_v/d_v.
Choose a set K of k marked vertices outside s; h_v=0 for every unmarked row. Marked h_v may be any nonnegative integer, including zero. F_v and d_v may vary with the solution and g. No initial degree bound on F_v, and no positivity condition away from the actual x. Define
 D=prod_(v!=s)d_v, B0(Z)=prod_(v!=s)F_v(Z),
 M=prod_(v!=s)max(2,||F_v||_1,d_v), H0=max(2,M||P||_1).
Empty products equal1. D,||B0||<=M. All known F_v(x)>0. The product identity gives
 DP(x)/B0(x)=C m_s beta^(sum h_v), a positive integer.
If x>(2H0)^(d+4), leading-term dominance forces deg B0<=deg P: |B0(x)|>=x^degB0/2 for x>2M, while B0(x)<=D P(x)<=M||P|| x^degP. Thus both DP and B0 have degrees<=d, norms<=H0. The effective evaluation-divisibility lemma (previous effective-two-row-completion Section1) then implies DP/B0 is a polynomial over Q. Briefly, integer pseudo-division yields b^q DP=B0 U+W with deg W<deg B0, ||W||<=(2H0)^(d+2); divisibility at x and large-x dominance force W identically zero. Therefore the exceptional multiplier admits the symbolic expression
 m_s(Z,y)=[DP(Z)/B0(Z)]/[C prod_(i in K)y_i],
where at the actual point y_i=beta^h_i. This expression is continuous for all Z>0 and all positive y_i, even at zeros of B0, because the polynomial factor cancels. This cancellation is essential; do not simply assume F_v has no positive real roots. If x<=(2H0)^(d+4), the desired bound on g already holds by taking logarithms.

## 2. Arbitrary forest: marked-variable determinant bound

Let a(U) be the number of antichains of U INCLUDING empty. The root-product polynomial R(m)=prod_roots f_v is multiaffine and has l1 norm<=a(U)<=2^r. Indeed recursively
 R(m)=sum_(I antichain incl empty)(-1)^|I| prod_(v outside union_(w in I)U_w)m_v.
This polynomial identity holds for arbitrary real multipliers, including zeros, by recursion; U_w denotes subtree of w.

Write R=R0+m_s R1. Substitute the known row descriptions and y variables; D R0 and D R1 are integer polynomials R0*,R1*, with combined l1 norm<=a(U) M (each monomial is a product of a subset of F_v and complementary denominators, with at most one power of any y_i). Define B=B0 prod_(i in K)y_i. Exact evaluation of
 E(Z,y)= C B R0*+D P(Z) R1* - D B Q(Z)
at (x,beta^h) is zero. This is obtained by eliminating m_s from Q=C(R0*+m_s R1*)/D. Coefficient norm is bounded by
 N=M^2[a(U)(C+||P||_1)+||Q||_1], J=1+ceil(log_beta N).
Every monomial in E has y_i degrees in {0,1,2}; no bound on the Z degree is required for the following determinant factor. Retain nonzero occurrences separately, so the norm estimate also applies before collecting identical monomials.

Sort the monomials by their actual integer exponent a*g+sum_i b_i h_i. Split adjacent gaps >=J. Every cluster sums to zero exactly: the lowest cluster sum is divisible by the next minimum power of beta, but its absolute value is <=N beta^(its largest exponent)<that power; iterate. For adjacent terms in a cluster, record
 (a'-a)g+sum_i(b_i'-b_i) h_i=delta, 0<=delta<=J-1.
The resulting integer matrix has one source column and k marked columns with entries in [-2,2]. The source column is independent of the other columns. Otherwise a rational kernel vector with source coordinate 1 exists, say (1,s_1,...,s_k). Deform Z=xt,y_i=beta^h_i t^s_i for t>0. Each monomial in a zero cluster acquires the same real power of t, so E stays zero. Reconstruct all row multipliers continuously using Section1 (known rows F_v(Z)y_i/d_v or F_v(Z)/d_v, exceptional row cancelled polynomial expression). The product identity P=C prod m holds identically. Away from the finite zeros of B0, E=0 implies Q=C R(m); continuity extends it through the zeros. Reconstruct labels from the forest. No label has a zero on (0,1] in t: a nonroot zero makes its parent -1, which must cross zero before t=1 since actual labels positive; repeat to root, contradiction to Q(xt)>0. Therefore all labels stay positive and
 P(xt)/Q(xt)=prod_v(1+1/f_v(t))>1
by telescoping the row identities. Letting t->0 contradicts P(0)=0 and Q(0)>0.

Thus select a column basis including the source, and a square full-rank minor of size l<=k+1. All other columns are linear combinations of the chosen marked columns alone (because source independent of them). Rewrite the exact equations with this basis: the source coordinate still equals g. Cramer's rule and Hadamard applied to the replaced column (delta) and remaining entries of absolute value<=2 yield
 g<=2^(l-1) l^(l/2)(J-1)<=2^k(k+1)^((k+1)/2)(J-1).
Together with the small-x branch this proves
 **g <= max{(d+4) log_beta(2H0), 2^k(k+1)^((k+1)/2) ceil(log_beta N)}.**       (F)
No high-scale, width, depth or total-size assumption, no fixed F_v, no marked-exponent bounds. The dependence on k replaces the determinant multiplier depending on every vertex. This extends earlier one-star rank with constant F_v and earlier no-star simultaneous polynomial allocation. The coefficient term log N still includes forest complexity through log a(U)<=r log2.

## 3. Single path: compressed graph with only k+1 vertices

Suppose U is a single path of any length r, ordered 1,...,r from root down, and s is the exceptional position. Write M_j=prod_(i<=j)m_i, M_0=1. The exact recursion gives
 P(x)-Q(x)=C sum_(j=0)^(r-1) M_j.
For j<s, M_j=prod_(i<=j)(F_i(x)/d_i) beta^lambda_j, lambda_j=sum_(i<=j)h_i.
For j>=s, M_j=(P(x)/C) prod_(i>j)(d_i/F_i(x)) beta^lambda_j, lambda_j=-sum_(i>j)h_i.
All products on the right exclude s. Multiplication by D B0 clears every denominator and yields the exact integer power sum
 D B0(P-Q)
 - C sum_(0<=j<s) D B0 prod_(i<=j)(F_i/d_i) beta^lambda_j
 - P sum_(s<=j<r) D B0 prod_(i>j)(d_i/F_i) beta^lambda_j =0.
Here polynomial factors evaluated at x; the apparent reciprocals cancel with B0. Every resulting term is an integer coefficient times a power beta^(a*g+lambda_j). Coefficient l1 norm, including occurrences, <=
 Np=M^2[(r+1)||P||_1+||Q||_1+r C], Jp=1+ceil(log_beta Np).
Indeed each cleared prefix or tail product has polynomial norm<=M^2.

Compress endpoint variables: on the left of s, successive prefix exponents depend only on the number of marked rows already passed. On the right, inverse-tail exponents depend only on the number of marked rows still remaining. The two empty states both have exponent0 and are identified. These are formal states (do NOT identify different nonempty states merely because their current numerical exponents happen to agree). Thus at most k+1 states including zero. Every term involves just one endpoint state, or zero for the first polynomial. Split into zero clusters as in Section2, allowing negative exponents by common integer shift. For adjacent terms with states i,j and Z-degrees a,b, make directed edge i->j with label b-a and actual gap delta in [0,Jp-1]:
 (b-a)g+lambda_j-lambda_i=delta.
If all signed cycle label sums were zero, integer potentials t_i with t_zero=0 would solve b-a+t_j-t_i=0 (choose arbitrary base in other connected components). Deform Z=xv, endpoint value y_i(v)=beta^lambda_i v^t_i for v>0. All zero clusters stay zero. Recover every known row's exponent factor by consecutive endpoint ratios, using ordinary prefixes on left and inverse tails on right; unmarked rows have identical states on both sides and ratio1. The right endpoint at j=r is the empty state. Set m_s(v)=P(xv)/(C prod_known m_i(v)) with the polynomial factor cancelled as in Section1; products of exponent ratios are positive, so continuity for v>0. The cleared path identity gives Q=C f_1 away from zeros of B0, then by continuity everywhere. The same positive-label argument contradicts the limit at0.

Hence there is a nonzero signed label sum on a fundamental cycle of some spanning forest of this multigraph. A fundamental cycle has length<=k+1 (loops/parallel edges allowed). Sum the exact edge relations to get an integer A!=0 with A g=sum signed delta, and g<=(k+1)(Jp-1). We obtain
 **g <= max{(d+4)log_beta(2H0), (k+1)ceil(log_beta Np)}.**                  (P)
This is elementary. Unlike the older g<=r J bound, the linear multiplier is the number of FREE exponent states, irrespective of the total length of the path. No bound on number of unmarked rows. Unlike the no-star simultaneous allocation bound, one row can be completely unrestricted. The coefficient term contains log r, not r times log r.

## 4. Factor-aware one-star residual in genuine five-source matches

Fix coprime monic P,Q in Z[X] satisfying the exact-cut assumptions. In genuine five-source cuts let beta=5,x=5^g, m_v=5^h_v 2^w_v A_v, with A_v the ordinary low-child product, w_v>=1. Ordinary parts of C and all A_v are pairwise disjoint squarefree, their product is ordinary part of P(x). Also C=gcd(P(x),Q(x)) bounded by fixed resultant. The inherited fixed-polynomial p-adic logarithm bound of Yu gives v2(P(5^g))=O_(P)(log(2+g)), hence r=O(log(2+g)). Factor P=X^j prod distinct monic nonmonomial irreducibles F_l, j>=1. Repeated nonmonomial factors ruled out for sufficiently large actual matches by ordinary squarefreeness and growing ordinary part (previous proof). Monomial P impossible for nonempty five-source high part since P(5^g) odd.

For each factor define O_l=ordinary part of F_l(5^g), positive for large g, and A_(v,l)=gcd(A_v,F_l(5^g)). Fix ANY exception s. Define
 R_l(s)=min{prod_(v!=s) A_(v,l), O_l/max_(v!=s) A_(v,l)},
 with max over empty=1. Let B_s=sum_l log_5 R_l(s).
Either leave F_l unassigned outside s, or assign its full polynomial to the outside row where A_(v,l) largest. Choose the option minimizing R_l(s). For the outside rows let G_v be product of assigned factors and b_v=2^w_v A_v/G_v(x), a positive rational. In the unassigned option factor contributes prod_outside A_(v,l) to numerator heights. In the assigned option, assigned denominator F_l(x)/max A_(v,l), remaining numerator product<=O_l/max A_(v,l); product height <=[F_l(x)/O_l] (O_l/max A_(v,l))^2. Reduction of rationals only decreases heights. Multiplying these inequalities and including cross charges yields
 sum_(v!=s) log_5 ht(b_v) <= 2 B_s+O_(P,Q)(log(2+g)).
Here ht rational is max reduced numerator,denominator; smooth logarithms of fixed F_l values O(log g) by Yu and constant-term 5-valuation; product ||G_v|| bounded by fixed product ||F_l||. This refines raw product of all ordinary mass outside the star; a whole fixed polynomial value may be absorbed in one outside row.

Choose ANY marked subset K outside s, |K|=k. For marked rows keep h_v free, and use b_v G_v as rational polynomial. For unmarked rows round h_v to nearest nonnegative integer multiple q_v g and write exactly
 m_v=[5^(h_v-q_v g)b_v X^q_v G_v(X)]_(X=x),
so the new free exponent is zero. Write
 Z_s(K)=sum_(v outside {s} union K) dist(h_v,g Z_nonnegative).
Total log M of these variable descriptions <= Z_s(K)+2 B_s+O_(P,Q)(log(2+g)), uniformly in s and K, because r=O(log g). Apply (P) or (F). Thus for every star and every K, along any sufficiently large genuine exact five-source match with fixed P,Q,
 **g <= C_(P,Q) (k+1)[Z_s(K)+B_s+log(2+g)]** on a single path,                  (4)
 **g <= C_(P,Q) 2^k(k+1)^((k+1)/2)[Z_s(K)+B_s+log(2+g)]** in arbitrary forest.  (5)
No high-scale condition needed for (5); coefficient term log a(U) is O(log g). Constants effective given the inherited effective logarithmic valuation bound. Equivalently the bracketed residual must exceed the corresponding inverse marked factor times g. With k fixed, this gives a linear residual obstruction while permitting one arbitrary multiplier and k arbitrary free exponents. With k growing, (4) retains linear dependence and (5) is a rank bound, not a uniform polynomial-in-k result for all forests.

In particular choose ALL outside rows marked on a path, k=r-1 and Z=0. For EVERY exceptional row s, B_s>=c g/log(2+g) for sufficiently large matches. There is some individual fixed irreducible factor l (which may depend on s and g) satisfying BOTH
 prod_(v!=s) A_(v,l)>=5^(c' g/log(2+g)),
 O_l/max_(v!=s) A_(v,l)>=5^(c' g/log(2+g)).
Hence even after ignoring one completely unrestricted row, it is impossible that every irreducible value has essentially all its ordinary part in that row or in one other row (up to subexponential residual o(g/log g)). This is stronger than the older raw outside-star mass bound: whole polynomial values in outside rows can be absorbed rather than charged as errors. It does NOT require three distinct large prime factors, nor does it exclude arbitrary splitting between the star and other rows. The earlier two-row comparable/incomparable residual bounds in their different description classes remain valid.

Further implication: if Z_s(K)+B_s=O(g^alpha) for fixed 0<alpha<1, (4) would require k+1>=c g^(1-alpha), impossible for r=O(log g). For arbitrary forest (5) forces k log(k+2)=Omega(log g), quantitatively liminf k log(k+2)/log g >=2(1-alpha) along a divergent family; in particular a bounded marked set cannot absorb sublinear residual. Proof take natural logs of (5); log prefactor=k log2+(k+1)/2 log(k+1), and k must tend to infinity. This is a necessary complexity condition, not proof of a bound on k. For beta=2 the algebraic theorems hold without change, but r=O(log g) does not follow from v5(P(2^g)); no automatic binary specialization.

## 5. Verification, literature and limits

Exact BigInt audit.mjs commit fa9e9a666792a2a227fe369fa97d4cdf047d6a73, blob 9e13392bd39dc65b33c73d3f7953b8a866f86dee, exact readback. Two deterministic runs of same implementation agree:75 synthetic paths,75 synthetic general forests,132 genuine-cut/exception systems from three known exact E outside H2 with artificial P,Q,282 total systems,412 marked row occurrences,641 unmarked,203 polynomial occurrences with positive real roots (the cancellation case),4811 antichains,15642 forest monomial terms,1801 path terms,387 zero clusters,15360 adjacent rows,282 exact rational rank comparisons and determinant bounds,105 compressed path bounds,696 nonzero-cycle witness edge checks,282 product-cancellation checks; max r10,k5. First run failed because prefix index in the TEST counted j+1 factors instead of j factors and omitted the empty prefix; corrected j as number of factors, prefix i<j with zero-based indices and star included iff j>star. Final runs pass; correction is in audit code comment. The mathematical prefix formula above uses correct indices. Artificial P,Q not genuine leading truncations, synthetic labels need not be prime, no finite regression proves general finiteness. No new Lean/kernel/axiom check or official checker.

Current web search verified open status on https://www.erdosproblems.com/1052 and GCL's qualified open snapshot https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/1052/ . Erdős Problem a Day report https://www.erdosproblemaday.com/report/1052 remains a finite component-box result and cites earlier Wall/Graham results; its independent audit of Maciejewski's 3-Higgs implication retained, no use of disputed global filters. Prior Left to Solve PR audit retained; no further upstream retries after earlier429. Literature search considered general hyper-/superelliptic effective bounds (Berczes-Evertse-Gyory 2013 DOI10.5486/PMD.2013.5748, and Berczes-Bugeaud-Gyory-Mello-Ostafe-Sha arXiv2310.09704) and moving target ST. No unrestricted moving-coefficient square theorem inferred or used. All new algebraic bounds are elementary; Yu1999 DOI10.4064/aa-89-4-337-378 fixed-polynomial valuation consequence inherited from previous primary audit, not freshly reread. No official submission, old repo, lease/role, or automation changes. H2 OPEN: no proof of necessary concentration/marked complexity bound, no forced deficient cut, no moving-degree uniformity, arbitrary dispersed factors, fixed-e binary escape and general X remain. No absolute a/e/X bound or justified completion percentage increase.
