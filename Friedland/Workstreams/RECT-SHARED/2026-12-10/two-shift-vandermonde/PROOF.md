# Two-shift Vandermonde normal jet and upper-boundary H3 tails
2026-12-10 JST. M: mathematical proofs of sufficient conditions; C: exact modular and arithmetic controls. Neither full RECT-H2 nor full RECT-H3 is solved. No Lean verification or official submission.
Exact targets: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2 and Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e. H2: a=3, 5<=b<c<2(b-1). H3: 4<=a<=b<c<(a-1)(b-1). Original point count r=ceil(abc/(a+b+c-2)); all actual factor coordinates must lie in 0,...,2abc before forall T.
Dependencies: Loewner conic normal-jet implication, commit bef69c5626e4e022aade7173ab8dd211929463e8, blob 549b440369c2fdfac16db660aae5c5a980fe7db0; [previous multipoles](../multipole-and-pencil-kernel/PROOF.md), blob 60d3d67212f3d00b37f30fe920d2b42d2368120f; [coupled multipoles](../coupled-multipole-bridge-rank/PROOF.md), blob 4cfd46e4ead565400b2908346039e5208de712ad (comparison of sufficient gates only). H3 uses the prior Hankel-Gale detector, Friedland/Research/2026-12-09/hankel-gale-receiver/PROOF.md, blob 4848abd6c942526ed2f673d736f8848b32b5c968, independently checked below for the relevant specialization. No reliance on an unmerged official proof or square conjecture closure. References: Friedland https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson https://arxiv.org/abs/math/0607191 ; Gesmundo--Lysikov--Steffan https://arxiv.org/abs/2212.09794 (related abstract bridge ranks, not used as a theorem here). No literature priority or full historical novelty claim.

## 1. Actual two-shift H2 theorem
For the original H2 format set
 r=ceil(3bc/(b+c+1)), p=r-b, q=r-c, u=2b-r, v=2c-r, k=p-u, l=v-q.
Assume k,l>0 (the method is not needed for every adjacent format). The critical range implies u>=1, q>=1. Suppose there are nonnegative integers S_1,...,S_k and T_1,...,T_l with sums u and q such that
  sum_j max(0,S_i-T_j) <= 3S_i+2 for every i,
  sum_i max(0,S_i-T_j) <= 3T_j+1 for every j.
Then the exact bounded original H2 tangent witness exists.
Moreover it suffices to test the balanced partitions of u into k and of q into l: these inequalities are feasible for some partitions iff they are feasible for balanced partitions (only this architecture is classified, not arbitrary tensors).

### 1.1 Label allocation
Use row group sizes 3S_i+2 and column group sizes 3T_j+1; each sum is r since r=3u+2k=3q+l. Reserve max(0,S_i-T_j) labels in every intersection; the displayed inequalities ensure both remaining margins nonnegative and with equal total. Fill the remaining nonnegative integer margins greedily. This defines two partitions of the same r labels. Choose distinct nonzero complex nodes x_h with distinct cubes, D=diag(x_h). All following constructions use those very same nodes.

### 1.2 Conic normal jet, with actual polynomial/reciprocal direction
Let P,Q be p by r and q by r full-row-rank annihilator matrices of actual long-factor column spaces U,V. Set A=ker[P;PD], B=ker[Q;QD], and use the same letters for their basis arrays. For conic first factors (1,x_h,x_h^2), the conormal is exactly M=A X B^T with diag M=0 (Loewner lemma).
Choose first factors (1,x_h,x_h^2+epsilon*w(x_h)) with w(x)=x^5-1/x. Its divided difference J has polynomial terms sum_{j=0}^4 x_h^j x_{h'}^(4-j) and reciprocal term 1/(x_h x_{h'}). The diagonal extension is irrelevant when diag M=0. After projecting by P on the left and Q^T on the right, and restricting to the conic kernel, terms with degree 0 or 1 on either side vanish. Only the two terms remain:
   L1 X R1^T + L2 X R2^T,
where L1=P D^(-1) A, L2=P D^2 A, R1=Q D^(-1) B, R2=Q D^2 B.
It is sufficient that this map together with diag(A X B^T) be injective. Indeed on all M in U tensor V the cross projection of the unperturbed Loewner product DM+MD vanishes. Thus for every nonzero epsilon the added cross constraint is implied by the original perturbed quotient equations. At zero the augmented equations are injective by the sufficiency hypothesis, so a nonzero maximal minor persists at some finite nonzero epsilon. This proves actual full tangent span, not a limiting tensor or independently assigned arm matrix.

### 1.3 Left literal shift blocks
In a left group with parameter s=S_i use 3s+2 nodes. Its evaluation matrix E has columns x^e for e=-1,0,...,3s; it is square invertible by Vandermonde after factoring out x^(-1). Choose the s columns of A as evaluations of x^(3j), j=0,...,s-1; let the s+1 rows of P be the dual rows of E^(-1) corresponding to e=3j-1, j=0,...,s.
P and PD annihilate A. In E coordinates the PD rows indexed j>=1 have separate pivots at 3j-2, all outside the P pivots; row j=0 vanishes on all exponents except 3s. Its value there is the coefficient at x^(-1) in the interpolation of x^(3s+1) on these nodes, equal to the nonzero constant term of the remainder of x^(3s+2) modulo the node polynomial (after multiplication by x). Thus [P;PD] has rank 2(s+1) and its kernel equals A. This also proves the s=0 block with no A columns. The two moment matrices L1,L2 are exactly the two insertions of C^s into C^(s+1), in rows 0..s-1 and 1..s.

### 1.4 Right literal shift blocks
For a right group t=T_j use 3t+1 nodes and E with exponents -1,...,3t-1. Take the t rows of Q to be evaluation rows for x^(3j), j=0,...,t-1; B consists of the t+1 dual columns for exponents 3j-1, j=0,...,t. All these rows and columns are taken from E^T and E^(-T), respectively. Then [Q;QD] has rank 2t, its kernel is B, and R1,R2 are the two coordinate projections C^(t+1) to C^t, using coordinates 0..t-1 and 1..t. This also covers t=0. Extend all local arrays by zero outside their groups. Globally the ranks and kernels have the required dimensions p,q,u,v. No independent variables are substituted for the literal products.

### 1.5 Exact kernel and diagonal interpolation
For a pair of groups (s,t), the output is the (s+1) by t matrix whose (i,j) entry is X_ij+X_(i-1,j+1), with out-of-range entries zero, and the input is s by (t+1). The boundary equations and recurrence give precisely
 X_ij=(-1)^j h_(i+j) for t<=i+j<=s-1, and zero otherwise.
So the kernel dimension is [s-t]_+. This is valid also for zero-sized blocks and s<=t. The kernels for different group pairs are a direct sum.
At a label h in the intersection of this pair, the diagonal equation on its kernel is
  sum_(d=t)^(s-1) h_d x_h^(3d) * S_h = 0,
  S_h=sum_(j=0)^t (-1)^j x_h^(-3j) B_(h,j).
Here the A row consists literally of x_h^(3i). In the right group, let ell_h(z) be its Lagrange cardinal polynomial. Since E is the ordinary Vandermonde matrix with row scaling x_h^(-1), B_(h,j)=x_h*[z^(3j)]ell_h(z). The rational function S_h of the right group nodes is not identically zero: fix x_h=1 and let all other distinct nodes approach zero, so ell_h(z) tends to z^(3t), and S_h tends to (-1)^t. This argument also covers t=0. Every S_h is a nonzero rational function on the SAME global node space; the finite product of their numerators and the Vandermonde denominators is nonzero. Thus choose actual nodes with all S_h nonzero and distinct cubes. The at least s-t reserved labels then give a nonsingular Vandermonde minor on the h_d coefficients. For s<=t there are no coefficients. Every diagonal test uses the intersection of the two actual label partitions, so all kernels vanish simultaneously. This proves the sufficient theorem in section 1.
The usual original maximal tangent minor is a polynomial of total degree <=2abc in the original factor coordinates, independently of the rational specializations used to prove nonvanishing. The iterated univariate root bound on {0,...,2abc} gives the official bounded integer witness, with the factors fixed before forall T. At expected r the lower bound is the dimension count.

### 1.6 Balanced allocations are optimal for this test
Fix T. The function f(s)=sum_j[s-T_j]_+-3s is convex on the real line. Replacing two S values differing by at least two by their one-step inward values preserves f<=2 by convexity, and reduces every column demand sum_i[S_i-T_j]_+ by discrete convexity. Repeat to balance S. Fix the new S and balance T in exactly the same way: g(t)=sum_i[S_i-t]_+-3t is convex, so g<=1 is preserved, and every row demand is nonincreasing by discrete convexity. Thus arbitrary feasible integer partitions imply balanced feasibility, and the converse is immediate. This is not an impossibility statement for mixed-support factors outside this construction.

## 2. New perfect family (independent of the earlier free-left-moment budget)
For any n>=2 set k=3n-2, l=3n+2, S_i=n for all i and T_j=n-1 for all j. Then u=kn, p=k(n+1), q=l(n-1), v=ln and r=kl=3u+2k=3q+l. Therefore
  b=(3n-2)(2n+1), c=(3n+2)(2n-1), r=9n^2-4.
Every pair requires exactly one label and row/column budgets are exactly l and k. Use one label per pair. All H2 hypotheses hold (c-b=2n, 2b-c>2, b>=5). Furthermore uv-pq=kl=r, equivalent to r(b+c+1)=3bc. Hence expected rank is exactly r. For all n>=3 the earlier multipole free-left-moment condition fails: H=ceil(p/u)=ceil(v/q)=2 and 4u>r because n>2. This gives an independent infinite family beyond those two particular prior gates, not a claim that no earlier proofs cover individual members.

## 3. Fixed-gap H2 tails, all even gaps and one parity for every odd gap
Let delta=c-b>=2 and b>=200*delta^2. Then r equals ceil(3b/2+3(delta-1)/4), since the real expected rank is this expression before the ceiling minus 3(delta^2-1)/(4(2b+delta+1)), a positive number <1/4, while the fractional parts of the limiting expression are multiples of 1/4. Thus k,l>0 and k+l=3delta. Write e=l-k. For even delta, e=0 or2; for odd delta, e=1 if b+(delta-1)/2 is odd, otherwise e=3. Also u>=90delta^2=10(k+l)^2 and q=u+(2k-l)/3.
We prove the balanced gates when e<=2, using bounds valid more generally for positive k,l with l-k<=2 and u>=10(k+l)^2. In balanced partitions S_i<=u/k+1, T_j>=q/l-1, so [S_i-T_j]_+ <= [u/k-q/l]_++2. If l<=k, then u/k<=q/l, and demands are at most 2l per row and 2k per column, below the smallest margins (3u/k-1 and 3q/l-2, respectively). If l>k then
 [u/k-q/l]_+ <= (l-k)u/(kl)+(2k+l)/(3l).
Row demand is at most 2u/k+3(k+l), column demand at most 2u/l+3(k+l). The smallest row margin is >=3u/k-1, and smallest column margin >=3q/l-2>=3u/l-3. Since u/k,u/l>=10(k+l), both suffice. All inequalities use the original expected rank, not a larger point budget. Thus all even fixed gaps and the specified odd parity hold beyond the explicit threshold. The other parity with e=3 is not asserted solved; integer and geometric coupling beyond this architecture remains a real task.

## 4. H3 upper-boundary tails for arbitrary first axis
Write a>=3, d=a-2 and c=(a-1)b-s, with integer s>=a. Let
  P=floor(((a-1)d+s)/a), tau=(a-1)d+s-aP in [0,a-1],
  P=dg+e, 0<=e<d, q=s-P, K=(a-1)P+tau,
  K'=q+(a-1)e.
The following are explicit sufficient conditions for the exact H3 witness (and H2 when a=3):
  e=0 OR tau*K'>=(a-1)^2*e*(d-e);
  b>=max(a,s+1,floor((P+1)(s-d)/(a-tau))+1).
Then r=(a-1)b-P is precisely the expected rank.
Indeed r=(a-1)b-floor(b*((a-1)d+s)/(ab+d-s)); the threshold makes the floor equal P, and the original strict range holds. Also P>=d and q=(a-1)(P-d)+tau>=1.
Use the earlier Hankel-Gale single-C-block theorem, blob 4848abd6c942526ed2f673d736f8848b32b5c968: for positive widths t_j, deficits z_j in [0,d], n_j=(a-1)t_j-z_j, total widths b and total labels r, the sufficient condition is z_j(c+z_j)<=t_j(q+(a-1)z_j). Its geometry is actual: the rank-one radial span is the preimage under polynomial multiplication of a subspace P0 P_(h-1), h=a-1-z_j; root swaps give its basis, coprimality kills own receiver, evaluation slots and a full-spark Gale matrix kill outside receivers. Common polynomial opens glue the local actual factors. Here we apply only its proved gate, not any unverified arbitrary interpolation statement.
Take g deficits d and one e if e>0, so N=ceil(P/d). Minimum widths are
  t_j=ceil(z_j(c+z_j)/(q+(a-1)z_j)).
Define alpha=sum_j (a-1)z_j/(q+(a-1)z_j). The stated remainder inequality gives alpha<=1: if e=0 this is immediate; otherwise alpha=1-tau/K+(a-1)^2 e(d-e)/(K K'). Also s-d=a(P-d)+tau>= (a-1)(N-1), because P-d>=N-1. The sum of unrounded widths is at most alpha*(b-(s-d)/(a-1)), hence sum ceil is strictly less than alpha*(b-N+1)+N<=b+1. Here b>=N-1 by the threshold. Being integral, the minimum widths sum to <=b; pad any one width. All are positive, all n_j positive, and their total is (a-1)b-P=r. This proves the theorem.
In particular if tau>=1 and P>=d+ceil((a-1)d^2/4), the remainder gate is automatic since K'>=(a-1)(P-d)+1 and e(d-e)<=d^2/4. If e=0 it works even at tau=0. For example a=5,s=15 gives P=5,tau=2,e=2,q=10 and the threshold b>=25; then all (5,b,4b-15) have expected rank 4b-5, although P is not divisible by d=3. Other examples and exact arithmetic checks are in upper_tail.log. This is an explicit unbounded consequence of the prior geometric theorem; no claim of novel geometry here. The failing remainder cases require a different architecture, not a counterexample to H3.

## 5. Scope and actual verification
Executed check_shift.py with Python NumPy 2.3.5 / Numba 0.65.1: 11 formats at GF1013 and GF1019, fixed nodes 1,...,r; all 22 literal shift/diagonal-kernel tests passed. For small jet sizes the whole jet was independently assembled and its rank matched. Twelve original full tangent matrix checks at epsilon=1 all passed. For larger jets the exact proved anti-diagonal kernel was tested directly, not a giant dense tangent matrix. No rank-based retries. The initial streaming invocation failed before running because streaming unavailable; the ordinary invocation completed.
Executed arithmetic.py: 44,252 formats 5<=b<=300, previous multipole and coupled sufficient-gate union (including conic case) 29,785, new balanced shift gate 2,567, overlap 156, additional 2,411 relative to THOSE gates, union 32,196. Five perfect cases additional relative to those gates. This is not a comparison against every earlier proof, and no global coverage percentage. 447 fixed-gap and 999 perfect-family arithmetic controls passed. The analytic proof is independent of these finite checks.
Executed upper_tail.py: 14,140 accepted (a,s) profiles, 56,560 exact integer width/rank controls at four b values per profile, 5,185 large-P automatic profiles. This checks the new arithmetic consequence, not a rerun of the old geometric Hankel-Gale proof or a direct H3 tangent computation. Several failing gates retained as examples. Source/log hashes verified on publication. No Lean or official checker, no submission or exact target closure. Remaining H2 odd-gap parity/failed shift allocations need genuine cross-group coupling or another method; H3 outside the stated gates remains open. Existing square research untouched.
