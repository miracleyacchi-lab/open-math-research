# Rectangular-prefix corank induction for uniform and heterogeneous shared Gale maps

Status M (general paper theorem conditional on earlier actual graph / dedicated / Grassmann incidence theorems), C (new executed exact arithmetic and finite-field certificates), Lean unverified, original Friedland conjecture open. Start LEDGER.md blob b131e0ab99470eaf3249d53400a698eea1f90de9. Read flexible-private-receiver/PROOF.md blob 661cc8ed5f1479363428210ebf61e66981c6e684, actual 2026-12-04/multiple-cut-gale/PROOF.md ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1, latest ledger. The earlier bilinear dedicated-receiver, two-sided Grassmann, and primitive Pluecker divisibility results are paper dependencies, not independently reverified in Lean. Sources checked: Friedland arXiv:0805.3777, Abo--Ottaviani--Peterson arXiv:math/0607191, Formal Conjectures exact statement. No archive-wide independent reproof or literature priority claim.

## 1. Actual shared map and rectangular submaps

Use the previous flexible-private-receiver notation: 4<=a<=b, S=a+b-2, D=ab-r=S+d=Ld+e, 2<=d<=b-2, 0<e<d, u=min(a-3,b-d-1), k=r-c, rd<=kD. Let f=r-kL>0 (f<=0 handled by prior direct sums), and choose any private counts Q_s between 0 and floor((d-e)/e), L+1+L Q_s<=b, and Lu>=e if Q_s>0. Define h_s=d-e-Q_s e, w=k-f-sum Q_s, Delta=we-sum h_s=kD-rd>=0. Each source with L+1 actual normal labels has relation space U_s dim d-e; the Q_s private receivers leave residual R_s dim h_s. Each shared receiver has quotient of dimension e with dual Lambda_k. The shared map J has independent scalar parameters alpha_{ksi}, each block M->sum_i alpha_{ksi} M_i modulo the receiver sum. The earlier graph/dedicated theorems justify these dimensions on nonempty generic opens. We do not allow arbitrary independent entries of the blocks or arbitrary normals.

Group sources by private count Q_i into types i=1..t, with counts f_i and common residual h_i. Write V_i=floor((b-L-1)/L)-Q_i. For 0<=F_i<=f_i, 0<=W<=w let J_{F,W} be the submatrix with F_i sources of each type and W shared receivers, with ALL r radial factors and the private choices of its sources still present. Deleting a shared row or source column is not deleting a radial point or changing D. Let H(F)=sum_i F_i h_i and
 N(F,W)=dim generic ker J_{F,W}.
The ranks of all finitely many submatrices simultaneously take their generic maxima on a nonempty open in the same actual factor and coefficient parameter space. Permuting entire source groups of the same type, including their private groups and coefficients, or permuting shared receivers preserves that family. Hence N depends only on the counts; generic projection dimensions coincide within each type or shared receiver class. This is not an assumption of exchangeability of an arbitrary fixed numerical matrix.

Boundary N(F,0)=H(F), N(0,W)=0, and N(F,W)>=max(0,H(F)-We). Overloaded rectangles (We<H(F)) are allowed and indispensable. At the dimension-count minimum one of the right/left kernels is zero; no derivative constraint requiring both nonzero may be imposed there.

## 2. Deletion identities and cross inequality (ordinary linear algebra)

Write E_i for unit vector in count coordinate i. For F_i>0 let P_i be dimension of projection of ker J_{F,W} to its last source of that type. The kernel of this projection is isomorphic to ker J_{F-E_i,W}. Thus
 P_i=N(F,W)-N(F-E_i,W).
For W>0 let T be the dimension of projection of the left kernel onto the last receiver's dual space. The total left kernel dimension is We-H(F)+N(F,W). Deletion gives
 T=e+N(F,W)-N(F,W-1).
For any positive count j<=F_i, projection to j sources of that type has dimension N(F,W)-N(F-jE_i,W)<=j P_i by generic symmetry. Likewise deletion of j shared receivers gives left projection dimension je+N(F,W)-N(F,W-j)<=jT. These are useful additional valid inequalities; current scans use nearest neighbors only.

For the same fixed selected source and columns, deleting one receiver row enlarges the kernel and hence cannot shrink its projection. Therefore P_i(F,W)<=P_i(F,W-1), for W>0 and F_i>0. Substitution gives
 N(F,W)<=N(F-E_i,W)+N(F,W-1)-N(F-E_i,W-1).
This cross-submodularity (equivalently cross-supermodularity of rank) holds for any fixed matrix with compatible submatrices, not only generic ones. On the common generic open it is an inequality for the count rank profile. Also N(F,W)<=N(F-E_i,W)+h_i and N(F,W)<=N(F,W-1). These cross inequalities constrain relations between multiple source and receiver blocks, beyond merely summing independent one-edge bounds.

## 3. Incidence inequalities on any rectangle

For a type i, let v_i=min(W,V_i). For j>=1 up to h_i define
 B_j=min_{0<=t<=L,(d+u)t<D} [ut+j min(L,floor((D-(d+u)t)/d))].
The previous two-sided Grassmann incidence applies to the selected source and v_i shared groups; L+1+L(Q_i+v_i)<=b. Specifically fix the source and its private cuts in the genuine enlarged graph spaces T_l of dimension d+u; impose the prior quotient independence for source normals modulo inactive subsets of receiver enlarged spaces. For a j-plane X in its residual R_s and a projective lambda in a receiver annihilator, stratification by t inactive enlarged spaces bounds relative incidence dimension by e-1-B_j. With v_i receivers it is at most j(h_i-j)+v_i(e-1-B_j). This bound is valid without any assumption about the total dimension of all other sources. It transfers by the prior proper incidence and nonempty open argument, because at most b labels are used for each local witness. All needed witnesses coexist as nonempty opens in the same actual parameter space.

If N(F,W)>max(0,H(F)-We), both right and left kernels are nonzero. At maximum rank in the independent scalar coefficients, every scalar derivative maps right kernel into image. This follows by pivoting on a nonzero maximal minor and differentiating the identically zero Schur complement. In particular every pair of right/left projection vectors annihilates all component evaluations. Applying the above incidence dimension bound to Gr(j,P_i) times v_i projective spaces P^{T-1} gives
 j(h_i-P_i)>=v_i max(0,T+B_j-e) for all 1<=j<=P_i.              (I)
It holds for every source type with nonzero projection. Also N<=sum_i F_i P_i and We-H(F)+N<=WT by injectivity into the direct sums of projections. No claim of an equality between commutative and noncommutative rank.

## 4. Recursive envelope theorem

Suppose U(F-E_i,W) and U(F,W-1) are proved upper bounds from smaller rectangles. Let n0=max(0,H(F)-We). Every candidate positive lower bound x on N with x>n0 must satisfy
 t0=max(ceil((We-H(F)+x)/W), e+x-U(F,W-1)).
Omit the second term if no predecessor bound used. If t0>e the candidate is impossible. For each present type i, define p_i as the greatest integer 0<=p<=h_i satisfying j(h_i-p)>=v_i max(0,t0+B_j-e) for all 1<=j<=p. Zero always passes. Then necessarily
 x<=sum_i F_i p_i, and x-U(F-E_i,W)<=p_i for every available column predecessor.
Indeed the actual T>=t0 by the deletion identity and average bound. The actual P_i<=p_i by (I) and also P_i>=N-U(F-E_i,W)>=x-U(...). The candidate test is monotone in x above n0: t0 is nondecreasing, p_i are nonincreasing, and the lower requirements increase. Thus binary search gives a proved upper bound. At x<=n0 always admit; do not use (I) to reject the mandatory dimension-count defect.

Independently cap U(F,W) by H(F), U(F,W-1), U(F-E_i,W)+h_i, and
 U(F-E_i,W)+U(F,W-1)-max(0,H(F)-h_i-(W-1)e)
whenever both predecessors available. All are valid by Section 2 and the dimension lower bound for the corner. The entire recursion can be carried out on the product of count intervals and 0..w, with no fixed upper bound on any count, starting at exact empty rectangles. Alternatively use any smaller window near the target and use the old flexible incidence envelope as boundary conditions. Our uniform scan uses depth 3 in each direction (at most 16 states), mixed scan depth 1 in each count direction and receiver direction (at most 8 states for two types). This is a computational restriction, not a restriction in the theorem. Uniform implementation replaces the per-type sum condition by P>=ceil(x/F); equivalent with one type. A simple exact packing inequality is also available: rank(F+F',W+W')>=rank(F,W)+rank(F',W') whenever enough disjoint groups are present, by setting cross coefficients to zero and intersecting the local generic rank opens. This last inequality and multi-block deletion have not been used in the reported scans.

At full layout, row rank k and triangular elimination are exactly as in the prior flexible theorem: each receiver normal sum is direct, private quotient equations determine residuals, any shared kernel vector lifts uniquely to the full Gale kernel. Thus N(f,w) bounds the original generic tangent corank delta_gen, via factor-through a rank-c Z with ker Z=rowspan Gale. Prior primitive Pluecker divisibility gives G=lcm(gcd(r,a),gcd(r,b),gcd(r,c)) | delta_gen, not necessarily | N. Therefore U(f,w)<G proves zero original corank; at expected r=ceil(abc/(a+b+c-2)), the complex generic rank equals r by dominance of the r-term map and parameter-count lower bound. Bounded integer witness follows by full tangent minor degree<=2abc and the grid polynomial lemma, not a new Lean kernel proof.

## 5. Examples with actual recursive inequalities

Example (a,b,c;r)=(6,12,34;49), d=7,D=23,L=3,e=2,Q=0,h=5,F=4,W=11,V=2. Old uniform envelope 4, new 0. The depth-three upper-cap grid (rows F=1..4, columns W=8..11) is
 [0,0,0,0]
 [1,0,0,0]
 [2,1,0,0]
 [4,2,1,0].
For target N>=1 the predecessors give P>=1 and T>=2+1-1=2. At j=1, B_1=3, v=2, so h-P<=4 < 2(2+3-2)=6; contradiction. All caps obtained recursively by above exact test.
Example perfect (6,18,44;r72), d=14,D=36,L=2,e=8,Q=0,h=6,F=16,W=12,V=7, G=36. Prior 36; new 28; hence original generic corank 0. Cap grid F=13..16,W=9..12:
 [33,28,25,22]
 [36,31,27,24]
 [39,34,29,26]
 [42,37,32,28].
No assertion of novelty against other prior methods; this very format also appeared in an earlier dual-jet-matroid certificate.
Mixed example (12,26,183;r261), d=15,L=3,e=6,G=3. Counts (1,26), private counts (0,1), residual dims (9,3), W=25. All uniform depth-three tests leave G admissible, old mixed envelope 12, new mixed depth-one 2<G. Similarly (12,29,203;r292), counts (1,24), private (1,2), residual dims (7,2), W=15, e=5, G=4: old mixed 10, new 3<G.

## 6. Executed numerical audit (not extrapolation)

Actual local Python exact scan, uniform all admissible Q, sorted fixed orientation 4<=a<=20,a<=b<=60,2<=d<=b-2,0<e<d, expected rank and nontrivial f>0: 93042 eligible, prior uniform flexible G-zero 40889; recursive depth-three gives 992 additional G-zero, 27 perfect and 521 with direct zero cap; 39260 strict cap improvements among previously nonzero cases tested. New uniform G-zero total 41881. All three previously recorded adjacent mixed additions (15,19,161;r238), (18,42,451;r670), (19,51,584;r868) now certified by uniform prefix caps 1,0,0 respectively, so those overlap the 992. No claim of novelty vs all prior methods or prior literature. Separate mixed adjacent-Q scan 4<=a<=12,b<=30 with qmax>=1,f>1: 1736 eligible, 1673 uniform-prefix zero, 2 additional heterogeneous-prefix G-zero beyond preceding mixed and uniform-prefix tests, 49 improved some mixed cap; no perfect extra. The implemented finite search is not exhaustive over all allocations or depth windows.

GF1009/GF1013: eight actual uniform configurations each, all 16 exact triangular certificates full shared column rank, 10 independent literal all-r Gale matrices full rank (6 large cases skipped literal due to size), 256 actual subrectangle ranks checked against computed bounds and cross inequalities; all first attempts. Two actual heterogeneous configurations per prime, 4 exact triangular certificates and 32 subrectangle checks, all first attempts; no large dense Gale tests for these. All r genuine rank-one radial pairs enter H. Exact modular rank pivots and dimension-maximal radial/normal/private ranks lift these concrete certificates to Q/C. These numerical tests do not prove the generic complex incidence results; the latter are paper arguments. No original dense tensor Jacobian, no local Lean/lake executable, no official checker or submission.

Reproduce: python -u scan.py 20 60 3; python -u mixed.py 12 30 1; OPENBLAS_NUM_THREADS=1 python -u verify.py; OPENBLAS_NUM_THREADS=1 python -u verify_mixed.py. Sources: Friedland 2012 DOI10.1016/j.laa.2011.05.008 arXiv:0805.3777; AOP 2009 DOI10.1090/S0002-9947-08-04725-9 arXiv:math/0607191; earlier actual graph, incidence and primitive-Pluecker proofs identified above. Remaining surviving positive coranks, arbitrary large normal dimensions outside current graph regime, and unrestricted original conjecture. 
