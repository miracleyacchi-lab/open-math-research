# Signed simultaneous approximation and protected Laurent norm at each actual source root
2026-12-15 JST. New: independent simultaneous approximations in each actual root tree, with signed remainders, no common-scale hypothesis, no coprimality of approximation denominator with source exponent. Polynomial bound on e in terms of the MAXIMUM positive-charge vertex count in ONE true-root tree, even with unrestricted total mark count, number of charged trees, total charge width and number of different weights. Exact localized quotient bound and unconditional charge-dispersion consequence. Binary variant for marks below a positively five-charged ancestor. No absolute X or H2 closure.

## 1. Protected Laurent norm lemma
Let b>=2 be integer, p a prime not dividing b, N>=1 with p|b^N+1. Let F(x_1,...,x_k) be an integer polynomial of degree <=1 in EACH variable (multiaffine). Suppose p|F(b^u_1,...,b^u_k), u_i nonnegative integers. Suppose for a prime ell not dividing b the reduction of F modulo ell is a NONZERO CONSTANT. Write C=||F||_1 (sum absolute coefficients).
For ANY positive integer t and ANY nonnegative integers q_i put
 g=floor(N/t), s=N-tg, rho_i=u_i-g q_i, r_i=t u_i-N q_i=t rho_i-s q_i.
Then
    log_b p <= t log_b C + sum_i |r_i|.                 (L)
No assumption t<=N, gcd(t,N)=1, positivity of rho or r, prime factorization of p-1, or lower bound on common scale g.

Proof. Let R=Z[1/b], and take the free rank-t R-algebra
 S=R[z]/(z^t+b^(-s)).
Here z is a unit. Let f=F(b^rho_i z^q_i) in S, and let J be the determinant of multiplication by f in this algebra. It belongs to R, hence has denominators only from b. Modulo ell, f is the same nonzero scalar as F, so J is nonzero (indeed its residue is this scalar to the t-th power). This is the crucial protection; does not require irreducibility or positive real roots, and works with SIGNED remainders.
Modulo p there is the evaluation z=b^g since b^(tg+s)+1=0 mod p. This evaluation is onto F_p and sends f to F(b^u_i)=0. Multiplication by f has image contained in the kernel of this nonzero linear functional, so J=0 mod p. No issue even if p|t.
Over C the algebra splits over t distinct roots z=b^(-s/t) omega, omega^t=-1. Hence
 J=prod_(omega^t=-1) F(b^(r_i/t) omega^q_i).
For each such factor, multiaffineness gives absolute value <= C b^(sum_i max(r_i,0)/t). Thus |J|<=C^t b^(sum_i max(r_i,0)).

Exact denominator improvement: define the Laurent polynomial
 V(U)=prod_(omega^t=-1) F(U^r_i omega^q_i).
Its coefficients are integers: they are symmetric integer polynomials of the full root list of T^t+1 (or algebraic integers invariant under all automorphisms of its splitting field). Each exponent is at least -t D, D=sum_i max(-r_i,0), since each variable has exponent 0 or1 in each of the t factors. For any t-th root of unity eta, r_i=-s q_i mod t, so U -> eta U replaces omega by eta^(-s) omega, permuting the factors. Hence V has only powers divisible by t. Consequently b^D J=b^D V(b^(1/t)) is an INTEGER. This denominator bound is essential: naive clearing by the degree in z and absolute rho would add avoidable order-t^2 losses.
Since b^D is a unit modulo p, p divides this nonzero integer. The archimedean bound gives p<=|b^D J|<=C^t b^(sum |r_i|), proving (L).

## 2. Simultaneous approximation, arbitrary exponents
Given L>=2 integer, partition [0,1)^k into L^k half-open cubes of side 1/L. The L^k+1 vectors of fractional parts of j(u_1/N,...,u_k/N), j=0,...,L^k, include two in one cube. Their positive index difference t has 1<=t<=L^k. Subtracting the corresponding integer parts gives integers q_i>=0 (since u_i>=0) with |t u_i-N q_i|<N/L. Thus (L) yields
 log_b p <= L^k log_b C + sum |r_i| < L^k log_b C+kN/L   (S)
for k>=1. For k=0 use the direct scalar bound p<=C instead. No near-commensurability assumption: the signed approximation exists for every weight vector. This is elementary pigeonhole, not an application of a transcendence or Diophantine black box.

## 3. Five source tree, arbitrary branching
Use assigned odd-a H2, e=4 mod8, with p_v ordinary distinct primes outside 2,5, row p_v+1=2^h_v5^w_v prod child p. True-root trees have root p dividing 5^e+1, half-order N=ord_p(5)/2 divides e (e/N odd). H=sum h_v>=1, W=sum w_v, and abundance F_T in (1,2) with p F_T=2^H5^W.
Mark every positive w_v, k such vertices, weights u_i=w_v. Polynomial recursively evaluates the same tree with 5^w_v replaced by individual variable x_i at each mark, so it is multiaffine, modulo 2 is -1=1, and actual evaluation is p. By induction ||F||_1<=prod_v(2^h_v+1)<=3^H: at each row use triangle and child norms >=1 (nonzero because actual value positive). Thus in (S) b=5, ell=2, log_5 C<=H log_5 3. Since p>5^W by 2^H>=2>F_T,
    W < H L^k log_5 3 + k N/L.                         (T)
For k=0, W=0 and (T) is immediate. All k, all positive weights, any number and arrangement of marks qualify. For a root subtree with N>=H, taking floor((N/H)^(1/(k+1))) (or 1 when the floor is 1, using (L) trivially t=1 and q_i=floor(u_i/N)) gives the optional relaxed bound W < (1+2k)H^(1/(k+1)) N^(k/(k+1)) when k>=1: floor >= half the real value, log_5 3<1; when L=1 use |r_i|<N trivially. If N<H, p<=5^N+1 and p>5^W imply W<=N, already stronger than this relaxed bound. Main claims use only integer L>=2 in (T).

## 4. Entire remaining five forest: local maximum instead of global width
Remove fixed 313->157->79, leaving height H=Y-6, weight W=e-X-1, Y=floor(X log_2 5). If empty, e=X+1, trivial below; otherwise H>=1. Let true-root trees indexed by i, with H_i,W_i,k_i,N_i as above. Set k_* = max_i k_i, K=sum_i k_i<=H. No bound is assumed on k_*, K, number of roots, charge width, or distinct weights. Sum (T) with any common L>=2:
 W < log_5 3 sum_i H_i L^k_i + (sum_i k_i N_i)/L
   <= H L^k_* log_5 3 + e K/L.                          (G)
With L=2H get the unconditional parameter inequality
    e < 2(X+1) + 2 H (2H)^k_* log_5 3.                 (U)
For each tree, k_i could be small even though the total number of positive vertices, the global width and the number of distinct charges are arbitrarily large. In particular bounding k_* (not global width) gives e=O_{k_*}(X^(k_*+1)). Prior single-mark-per-tree theorem has smaller constants at k_*=1 and is retained. The new part is arbitrary multiple marks per tree, independently approximated, without any common block/residual assumption.
More precise unconditional charge dispersion: for any integer m>=0 and real 0<delta<1, let W_low be sum of all W_i over trees with k_i<=m. By applying (T) to only these trees, using L=ceil(H/delta) (>=2), one obtains
 W_low <= H L^m log_5 3 + delta e.                      (D)
Non-strict accommodates empty set. If e grows faster than every fixed power of X in actual solution families, H=O(X), and for every FIXED m the ratio W_low/e ->0 (first fix delta, then let delta down to zero). Thus essentially all five charge must occur in individual trees whose internal count of positive-charge vertices tends to infinity in this precise weight-distribution sense. Having many isolated or small marked trees, even with distinct arbitrarily large charges, cannot cause such growth. No proof of existence of such families.
For any e>2(X+1)+2H log_5 3, (U) implies
 k_* > log_(2H)((e-2(X+1))/(2H log_5 3)).
This is quantitative and independent of total width.

## 5. Each disjoint quotient group separately
Take any actual complete root group of Q=(5^N+1)/(5^n+1), n>=1, N/n odd integer >=3 (e.g. adjacent arbitrary strict divisor-chain groups of e/4, previous report). All root half-orders N_i<=N. Let H_g,W_g,k_g denote height, own total charge and maximum positive-charge count in ONE root tree of the group; H_g>=1 when nonempty. Its abundance gives log_5 Q < H_g log_5 2+W_g, while log_5 Q > N-n-1 >=2N/3-1. Apply (G) just to this group with L=3H_g:
 W_g < H_g (3H_g)^k_g log_5 3 + N/3.
Consequently
   N < 3[1+H_g log_5 2+H_g(3H_g)^k_g log_5 3].         (Q)
In particular for every odd prime q|e/4 the LAST quotient n=e/q gives (Q) with N=e and local H_g<=Y-6. If e is superpolynomial in X then EVERY such last quotient must contain a SINGLE actual root tree with unbounded positive-charge count (uniform over q). This is independent of all trees and resources in other quotient groups, and does not assume bounded total group width. It complements earlier projected width carry bounds.

## 6. Binary analogue with a protecting charged ancestor
On remaining odd binary source Q=(2^a+1)/3, select arbitrary marked vertices such that each has at least one ancestor INCLUDING ITSELF with positive w. At each such vertex mark its full h_v (can also mark a positive part with the remainder kept in h0). Denote U selected h mass in a true-root tree, H0 unselected h mass, W total five charge, k mark count. Set c_v=2^(unselected portion of h_v)5^w_v; F recursively replaces marked 2-power by variable. Modulo 5 each charged ancestor has its entire row polynomial congruent to -1. Thus every marked variable is erased in the root polynomial mod5 (even for overlapping ancestors). Its surviving constant is the actual root p mod5, nonzero by ordinary supply. Use (L),(S) b=2, ell=5, valid for signed residuals even in arbitrary pure subtrees BELOW charged ancestors.
For unmarked vertices c_v+1<=2^h_v c_v, and for marked vertices c_v+1<=2 c_v. Norm <=2^(2H0+k)5^W, since c_v may equal1 but child norms>=1. With k>=1 we have W>=1, so p>2^U by pF_T=2^(H0+U)5^W and F_T<2. Thus
   U < L^k(2H0+k+W log_2 5)+ k N/L,                   (B)
N=ord_p(2)/2<=a. Unlike five side, no claim of protection for arbitrary binary marks above all charged rows.
Aggregate any nonempty selection, with K total marks, k_* max count per marked tree, global H0=a-Y-2-U and X total binary five charge. Sum (B), using L=2 max(1,K), to obtain
 a < 2(Y+2+H0)+2 L^k_* (2H0+K+X log_2 5).
Number of selected trees <=X (each has positive five charge), so K<=k_* X. Residual H0 includes all rows not selected, especially unprotected pure portions above charged rows; no unconditional bound on it. This is not an odd-a cap independent of X,H0,k_*. For arbitrary binary marks an unprotected norm may vanish; protection is explicit.

## 7. Further binary variant: arbitrary marks, restricted 3-power approximation denominator
The scalar-protection assumption of (L) can be replaced by any condition ensuring the multiplication determinant is nonzero modulo some ell!=b. In the assigned odd binary source, take b=2, ell=3, N odd, p!=3, and t=3^j (j>=0), with ANY integer multiaffine F giving actual p at x_i=2^u_i. No charged-ancestor condition. Indeed modulo 3 the monic polynomial z^t+2^(-s) has the SINGLE root z0=2^g with multiplicity t: z0^t+2^(-s)=0 since 2^N=-1 mod3, and characteristic 3 gives z^t-z0^t=(z-z0)^t. In the basis 1,(z-z0),...,(z-z0)^(t-1), multiplication by f is triangular with constant diagonal f(z0)=F(2^u_i)=p mod3, nonzero. Hence its norm determinant is nonzero modulo3. The exact denominator and absolute-value proof is unchanged, so (L) holds for these denominators without any protection on the marked positions.
For arbitrary marked h portions in an odd binary tree (H0 unmarked total, U marked total, W five-charge, k marks), the same crude norm <=2^(2H0+k)5^W applies. Here p=2^(U+H0)5^W/F_T>2^(U-1) even without W>0. Thus for every t=3^j and arbitrary nonnegative integers q_i,
 U < 1+t(2H0+k+W log_2 5)+sum_i |t u_i-N q_i|.          (B3)
This adds a general unprotected-mark inequality including pure paths, at specified denominators. Ordinary simultaneous pigeonhole does NOT guarantee its good denominator is a power of3; we do not infer (S) for arbitrary binary marks or claim a bound on all binary pure height. It may nevertheless be paired with any actually established 3-power approximation or used as an exact obstruction to a proposed charge configuration.

## 8. Scope and sources
A new norm method using modular scalar protection and exact signed Laurent denominator, removing the common-scale hypothesis and the need for a proof of irreducibility after signed residue choices. All claims arbitrary-size, necessary not sufficient. Absolute X,a,e upper bound remains open; no Lean kernel checking, official H2 completion, actual new UPN, or comprehensive priority claim.
- Official assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Prior integer shadow nonvanishing: https://github.com/miracleyacchi-lab/open-math-research/tree/3d9db8e98c1584e4911acaafb227251df21a22ab/Erdos1052/Reports/source-integer-frontier-20261215
- Prior multi-mark common-block resultant (direct predecessor for multiple labels, different hypothesis): https://github.com/miracleyacchi-lab/open-math-research/blob/e24ed8abd8cce3ab610ac350431939fa0ae6d7fa/Erdos1052/Reports/multi-mark-resultant-threshold-20261215/PROOF.md
- Earlier one-mark-per-tree square budget: https://github.com/miracleyacchi-lab/open-math-research/blob/4bea9eb350e30cfce85cabfa0c6781be76873c9d/Erdos1052/Reports/internal-mark-order-budget-20261215/PROOF.md
- Prior global/quotient positive-charge WIDTH bound (different parameter): https://github.com/miracleyacchi-lab/open-math-research/tree/b9173bc4126155df97d209e7a6ab4d565941b3e7/Erdos1052/Reports/projected-marked-carry-20261215
- Fixed components and transfer identities: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
Reproduction: python3 check.py. Exact arithmetic controls check determinant norm, denominator, mod protector, divisibility for genuine local prime root examples (not whole UPN), and simultaneous pigeonhole; source-blind examples only test the algebra.
