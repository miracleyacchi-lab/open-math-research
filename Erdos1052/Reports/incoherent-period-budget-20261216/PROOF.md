# Coherent cancellation, harmonic repetition budget and effective mixed-period obstruction
2026-12-16 JST. Continuation of source-polynomial-identity-20261216. New: cancel every symbolically coherent repeated-word denominator before assigning cyclotomic factors. A global weighted harmonic budget governs remaining denominators, forces a stronger mixed-charge packing cost, and gives an effective bound for arbitrary pure OR mixed periods whenever the primitive binary packet is composite. Also an index-divisibility obstruction for singleton primitive packets. No absolute X cap or Lean/official verification.

## 1. Exact setting and inherited dichotomy
Assigned odd-a single-five H2 e=4 mod8. Delete isolated binary root 3 and fixed five base 313->157->79. Binary source R=(2^a+1)/3, row p+1=2^h5^w prod children, ordinary primes distinct, all binary nonbase p=1 mod3. Full binary smooth budgets H2=a-Y-2, W2=X, Y=floor(X log_2 5). In particular X log_2 5<a. Use disjoint selected individual row own-height portions and selected repeated words, arbitrary even/odd periods and mixed charge, arbitrary residual forest. K'=number of individual marks plus sum (period length+1). H0=unselected own height. Following preceding report, introduce one 2^u-variable per individual mark, per word multiplier own height and per total repeated own height. Actual five powers remain coefficients. Grouping equal variables with occurrence/degree bounds d_i is allowed. m distinct variables have sum d_i u_i<=2a. For integer resolution A>=4 put L_i=A max(1,m)d_i, T=prod L_i (empty 1). Approximate with 1<=t<=T and q_i>=0 integers:
  eps_i=t u_i/a-q_i,   |eps_i|<1/L_i,   sum d_i |eps_i|<1/A
(nonempty selection; empty selection trivial). Write g=floor(a/t), s=a-t g, r_i=u_i-g q_i and substitute Z_i(v)=2^r_i v^q_i. Raw recursive root rational functions have integer-polynomial numerators/denominators before substitution. Preceding integer-root coefficient argument implies either
  a <=2T[ 2H0+2X log_2 5+2K'+log_2 3+3T+4 ],          (N)
or the exact rational-function identity
  3 prod_p f_p(v)=2^s v^t+1.                           (ID)
The earlier proof also yields under (ID)
  Y+2+H0 < a/(A t).                                   (D)
No residue assumption needed for (N). Here T=(A max(1,K'))^K' when not grouping equality. We strengthen the ID branch below.

## 2. Coherent versus incoherent period denominators
For each selected repeated block j, let k_j>=1 be its actual repetition count, H_j,W_j the representative word charges, M_j=2^H_j5^W_j, U_j=M_j^k_j. The symbolic period multiplier after substitution is a positive dyadic-rational-coefficient monomial M_j(v), full repeat multiplier U_j(v) also monomial. Let q_{M_j}=sum of q_i of word multipliers (count occurrences), q_{U_j} the total-repeat variable's q. Define delta_j=q_{U_j}-k_j q_{M_j}. Then
  U_j(v)/M_j(v)^k_j=(v/2^g)^delta_j
as rational functions, since their exact values agree at v=2^g. A block is coherent if delta_j=0. At a coherent block use the polynomial affine update
  p' = M_j(v)^k_j p - V_j(v) sum_(r=0..k_j-1) M_j(v)^r
instead of the unreduced rational formula. No M_j(v)-1 denominator is introduced. Thus after substitution and symbolic cancellation, one may represent each f_p(v) by dyadic-coefficient polynomials whose denominator is EXACTLY the product over INCOHERENT blocks of that tree of M_j(v)-1 (not necessarily reduced beyond this). Unselected and ordinary rows introduce no denominators. One needs no bound on the size of the expanded coherent polynomials for ID arguments; (N) still uses the original efficient representation. If q_M>0 and delta!=0, M(v)-1 and U(v)-1 have no common complex root: common z gives (z/2^g)^delta=1, hence |z|=2^g, contradicting |M(z)|=M_j>1. This does not assert no cancellation with V or lower/other factors.

Identity implies existence of some incoherent block: otherwise all f_p polynomials over Z[1/2], at v=0 equation (ID) gives 3 times a dyadic rational equal to 1, impossible.

## 3. Harmonic budget (unconditional for the approximation)
Let eps_U and eps_word=sum eps_i across a word. Actual total own height k_j H_j gives
  delta_j=k_j eps_word-eps_U.
For incoherent blocks,
  |delta_j|/k_j <= sum_word |eps_i|+|eps_U|/k_j.
Sum over all incoherent j; selected blocks are disjoint in occurrence accounting, even if variables are equal:
  sum_incoh |delta_j|/k_j <1/A.                         (H)
In particular k_j>A |delta_j|>=A, strict. This applies regardless of whether ID occurs. Each incoherent block repeated more than A times, even if q_word is positive. The visible-dormant estimate of the previous report is a special case.

For any nonnegative weight z_j (e.g. H_j, W_j or H_j+cW_j), if some incoherent z_j>0, Cauchy gives
  A (sum_incoh sqrt(|delta_j| z_j))^2 < sum_incoh k_j z_j. (C)
In particular H2>=sum k_j H_j, X>=sum k_j W_j, so
  X > A (sum_mixed_incoh sqrt(|delta_j| W_j))^2          (X)
when nonempty, and analogously H2>A(sum_incoh sqrt(|delta_j| H_j))^2 and
  a-1 > A (sum_incoh sqrt(|delta_j|(H_j+W_j log_2 5)))^2
if incoherent blocks exist, by H2+X log_2 5<a-1 (using Y=floor and strict fractional part<1). It follows that if A>=X, every incoherent block MUST be pure dyadic. More generally A>=max repetition count of selected mixed blocks suffices.

## 4. Cyclotomic transfer after cancellation and all-source coverage
Let g0=gcd(a,t)=gcd(s,t) odd. For d|g0 define primitive integer irreducible polynomial
  F_d(v)=Phi_(2d)(2^(s/g0) v^(t/g0)).
Their product is 2^s v^t+1; irreducibility proved in preceding report by the odd-order root of unity unramified-2 valuation argument. Under (ID), using the representation after coherent cancellation, each F_d must divide the numerator of at least one true-root rational function, say p_d. Dyadic denominators clear and Gauss lemma gives at actual v=2^g
  Phi_(2d)(2^(a/g0)) | p_d prod_(incoh j in tree p_d)(M_j-1). (F)
Thus every actual prime of that group other than possibly p_d is supplied by an incoherent period in ONE tree. All group factors disjoint and squarefree since full 2^a+1 is squarefree by actual supply. Let S={p_d:d|g0} distinct representatives, |S|<=tau(g0), and R_out=(2^a+1)/prod_(p in S)p. Includes fixed prime 3. Then
  R_out | prod_incoh (M_j-1),
  log_2 R_out < sum_incoh (H_j+W_j log_2 5) < a/A.    (R)
Last inequality follows from k_j>A and H2+X log_2 5<a-1. Thus exact ID concentrates all but an a/A log-mass in at most tau(g0) true roots, regardless of selected topology. Stronger than previous inactive-root coverage: even ACTIVE nonrepresentative roots must be supplied. For each group the period product is local to its representative tree.

## 5. Strengthened mixed transfer packing and effective bound
For any original true root p|Phi_(2d0)(2), ord_p2=2d0, its group in (F) is d=d0/gcd(d0,a/g0). The group identity follows from exact order of 2^(a/g0) and squarefree source. Call p high-index when d0>=a/(2A). Such a p cannot divide 2^H_j-1 of a pure incoherent block: would imply 2d0|H_j, but k_j>A and H_j k_j<=H2 give H_j<a/A. In particular every primitive-packet root p|Phi_(2a)(2) is high. By (F) every primitive root except at most one must be assigned to a MIXED incoherent word in the single tree p_g0. Write n_p=ord_p5 and lambda_p=n_p/gcd(n_p,2a) for primitive p. If assigned to word j, p|(2^H_j 5^W_j-1) gives exact order relation
  lambda_p|W_j,   n_p/gcd(n_p,W_j)=2a/gcd(2a,H_j).
Choose disjoint bins B_j of assigned primes; each nonempty bin needs W_j>=lcm_(p in B_j) lambda_p. By (X)
  X > A (sum_nonempty B_j sqrt(|delta_j| lcm_(p in B_j)lambda_p))^2. (P)
In particular with primitive packet set L having >=2 roots, delete one p and partition remaining roots, minimizing the squared sum of sqrt(lcm) over all partitions and omissions. Call this finite cost C_sqrt(L) (empty cost 0). Identity requires
  X > A C_sqrt(L) >= A,
and also X>A times max of assigned lambda values. Equality case forbidden by strict approximation error budget. Thus if X<=A C_sqrt(L), (N) holds for arbitrary even/odd, pure/mixed repeated words. It suffices that two primitive roots individually have lambda_p>=X/A. Same packing generalizes to all high-index roots by allowing deletion of at most one per group d in (F), and defining lambda_p=n_p/gcd(n_p,2d0) for p in packet d0. If any such roots remain, identity requires X>A times the corresponding squared-sum relaxation; arbitrary groups allowed to share bins in this relaxation (a weaker necessary condition).

**Main effective corollary:** choose A=max(4,X) (X integer), or smaller if all selected mixed words have repetition count <=A. Then no incoherent mixed block exists. If primitive packet Phi_(2a)(2) is composite, its at least two roots cannot both be represented by p_g0, and missing root cannot divide any pure incoherent M_j-1. Hence ID impossible and (N) holds with this A for EVERY selected representation including arbitrary mixed even periods. In particular if all binary own height is covered (H0=0), then a=O_(K')((X+1)^(2K')) for each fixed K'>=1. No upper bound on K' is assumed in (N), and no absolute X bound follows. More generally for fixed K', X=o(a^(1/(2K'))) and H0=o(a/(X+1)^K') along a->infinity contradict (N) whenever primitive packet composite.

## 6. New index-divisibility obstruction even for singleton primitive packet
Suppose A>=X, or any condition making all incoherent blocks pure. Under ID, each group d of (F) must contain at MOST ONE high-index true root (even if that root is inactive), by (F) and H_j<a/A. Hence no two distinct original packet indices d0|a with d0>=a/(2A) may map to the same group d=d0/gcd(d0,a/g0): each original packet nonempty, all their prime factors distinct. This does not require the primitive packet composite.

Take any prime q|a, alpha=v_q(a), beta=v_q(g0). If beta<alpha and q^(beta+1)<=2A, consider distinct d0=a/q^beta and d1=a/q^(beta+1). Both >=a/(2A), and their q-exponents alpha-beta and alpha-beta-1 are both <= v_q(a/g0); all other exponents unchanged. They map to identical group (g0 with q^beta removed). Contradiction. Thus beta<alpha forces q^(beta+1)>2A, equivalent to
  J_A = gcd(a, lcm(1,2,...,2A)) | g0 | t.              (I)
Combining with degree bound (D), identity requires
  a > A J_A (Y+2+H0).                                  (J)
In particular if each full prime power dividing a is <=2A, then J_A=a and ID impossible (N) follows). More generally whenever a<=A J_A(Y+2+H0) and incoherent blocks pure, (N) follows regardless of primitive-packet primality. This is an all-size index constraint, not a claim that the required smoothness holds generally. For A=max(4,X), J_A explicit from a and X; if X grows while a is insufficiently rough, this eliminates ID in addition to the composite-packet criterion. Computing gcd with lcm need not enumerate all integers: J_A=prod_(q|a) q^min(v_q(a),floor(log_q(2A))).

## 7. Scope
No universal absolute bound on X, a or e; no proof that primitive packet is always composite, no global bound on representation size K', no exclusion of a prime singleton packet with sufficiently rough exponent, and no claim all mixed identities impossible for fixed small resolution. Inequality (N) is conditional on nonidentity; sections 5-6 give explicit sufficient conditions for that branch. Finite arithmetic tests below are supplementary, not actual UPN witnesses or Lean verification.
Sources:
- preceding source polynomial identity https://github.com/miracleyacchi-lab/open-math-research/tree/3db2ca586dbc110f33cc4e854b32c9d503991f60/Erdos1052/Reports/source-polynomial-identity-20261216
- effective source replacement and selected representation https://github.com/miracleyacchi-lab/open-math-research/tree/cea042ab79155bdd5c9d49bb05fa7645d31654c9/Erdos1052/Reports/effective-source-replacement-20261216
- assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
