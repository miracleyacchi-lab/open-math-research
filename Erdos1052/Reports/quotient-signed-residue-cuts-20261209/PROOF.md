# All-precision signed-residue cut bounds inside odd plus-power quotients
2026-12-09 JST. M/C/O: mathematical proof and actual exact finite controls; original H2 OPEN. Start ledger 3f83d7dd5c41dfa5cc2a251e64386637deb4c5ea (5412 lines); concurrent ledger d409e447216f8f422fe2cd0a587672333702c684 (5416 lines) includes the complete zero-charge quotient classification. Compared cross-source-subset-charge, zero-charge-quotient-rigidity, dual-cut residue, arbitrary signed cuts, antichain-pruning, polynomial-cut, all-length-fibonacci and related prior records; targeted review, not an archive-wide independent reproof. New contribution is the exact alternating low-digit residue for arbitrary odd multiplier, and its simultaneous sign/parity/direct-factor obstruction. The signed truncation norm and complete-forest cancellation are inherited methods, rederived here. No assertion of worldwide priority.

## 1. Setup
Exact E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a,e>=1, P distinct ordinary primes outside 2,5. All literal H2 premises retained; the new lemmas hold for this broader balance. Unique ordinary supply gives finite disjoint complete source forests. Let beta=2 or 5, gamma=7-beta, and m>=1, t>=3 odd. Suppose Q=(beta^(tm)+1)/(beta^m+1) is an actual factor of the corresponding source beta^N+1. Put x=beta^m,D=(t-1)m,c=v_gamma(Q). Let S be the complete intrinsic ordinary forest of Q. Each vertex p has row p+1=M_p prod children, M_p=beta^h_p gamma^w_p, with M_p even >=2. Write H_A=sum_A h, W_A=sum_A w and F(A)=prod_A(1+1/p).
Cancellation: Q F(S)=gamma^c beta^H_S gamma^W_S <2 beta^D, since Q=1-x+x^2-...+x^(t-1)<x^(t-1) and F(S)<=F(P)<2. In particular Q is odd for both bases (for beta5, c=0). No bound on cross transfer, the odd multiplier t, number of ordinary labels, leaves, degree or depth.

## 2. Signed arbitrary-antichain truncation
Take a nonempty vertex antichain A, choose epsilon_v in {-1,+1} independently. Let U be the union of its complete descendant subtrees, V=S minus U. Let r_- count the negative signs. Replace the label at each cut v by epsilon_v, evaluating every ancestor by the original row polynomial M_p prod child - 1. Let R be gamma^c times the resulting root product. Define s_v=sum h over strict ancestors of v and
  T=min_(v in A) [s_v+v_beta(|p_v-epsilon_v|)].
For T>=1,
  R == Q mod beta^T,     sign R=(-1)^r_-,     gamma^c|R,
  |R| <= 2^r_- gamma^c beta^H_V gamma^W_V.               (A)
When beta=5, R is odd.

Proof: every truncated label odd nonzero, because row M is even. Its sign is sign of the product of child labels (positive M*odd>=2, negative <=-2). Changing one cut label changes the root product by a multiple of beta^(s_v+v_beta(p_v-epsilon_v)), from each ancestor multiplier; telescope over cuts. Direct gamma^c preserves congruence. For the norm, positive visible labels have absolute value <=M_p prod abs children. Each negative visible vertex has a negative child; choose one, partition negative visible labels into upward paths ending downward at distinct negative cuts. Along such a path abs label u_i=K_i u_(i-1)+1, u_0=1, K_i=M_i prod other abs child labels>=2, hence u_j/prod K_i=1+sum_{i<=j}1/prod_{k<=i} K_k<2. Thus the total negative correction is <=2^r_- and is STRICTLY less if r_->0 (negative cuts with no visible chain cost no factor). Multiply positive factors and gamma^c. This includes cuts at roots, empty visible core, and all sign patterns.

## 3. Exact centered residue of arbitrary odd quotient
Let
  k=min(t-1,floor((T-1)/m)),
  C_k=sum_{j=0}^k (-x)^j.
Then Q == C_k mod beta^T, sign C_k=(-1)^k and
  (1-1/beta) beta^(km) <= |C_k| <= beta^(km) <= beta^(T-1).
Indeed finite geometric sum gives |C_k|=(x^(k+1)+(-1)^k)/(x+1). The bound also holds at k=0. Consequently C_k is a least-absolute representative modulo beta^T. Any integer congruent to it but not equal to it has absolute value >= beta^T-|C_k| >= (1-1/beta) beta^T.
Define precision gain L as follows:
  L=T if r_- and k differ in parity, OR beta=5 and k is odd, OR gamma^c does not divide C_k;
  L=km otherwise.
(The parity condition for beta5 uses Q odd and R odd, while C_k is even when k odd.) Each listed condition forces R!=C_k, respectively by sign, parity, divisibility. Thus (A) implies
  |R| >= (1-1/beta) beta^L.
Combine with (A) and the exact total smooth product:
  (1-1/beta) beta^(L+H_U) gamma^W_U < 2^(r_-+1) beta^D.  (B)
This elementary theorem applies to arbitrary t, cuts, signs, and arbitrarily many hidden descendants. It keeps the entire quotient degree D, rather than tm, and the full T whenever the centered residue is disallowed, not just a first nonzero digit.

## 4. Five-source consequence without a cardinality penalty
For beta=5, gamma=2, the odd-quotient forest has c=0 and W_U>=|U|>=r_-. Thus (B) gives
  5^(L+H_U-D) * 2^(W_U-r_-) < 5/2,
hence
  L+H_U <= D.                                            (C)
In particular any ODD number of negative cuts forces L=T for every precision: if k is even the signs differ; if k is odd the centered residue is even. When all chosen signs are negative, any odd-size antichain therefore obeys
  T + sum_U v5(p+1) <= (t-1)m.                           (D)
No assumption bounds the number of chosen vertices or hidden descendants. In particular one cut at ANY vertex v gives, with s_v=sum strict-ancestor five heights and H(T_v)=complete subtree five height,
  s_v+h_v+H(T_v) <= (t-1)m,
  s_v+2h_v+sum_(strict descendants)h <= (t-1)m.
In particular h_v<=floor(D/2), all sizes. For even r>=2 negative cuts with all individual precisions >=T, drop a cut with least subtree five height and use (D): (1-1/r) H_U+T<=D. Regardless of parity, (C) gives H_U+km<=D. Also if any cut admits both signs at precision T (sufficient that s_v>=T), choose signs to make r_- odd, recovering (D) for the entire antichain. This choice changes no hidden vertex set. For beta2, (B) gives
  L+H_U+floor(W_U log_2 5) <= D+r_-+1.
If beta2 pure and m>=2, exact QF=2^D, the norm is strict when r_->0, and otherwise centered lower bound is strict relative to 2^(L-1) (c=0; for k=0,L=0; k>=1,x>=4). Thus L+H_U<=D+r_- in that class. The pure corollary is now largely superseded by the concurrent stronger pure classification (section 6), not counted as new closure of a pure class.

## 5. Global multi-packet dispersion consequence
Select any disjoint five-source odd-quotient intervals from an odd-quotient divisor chain of e (chain length arbitrary). For each Q_i with D_i=(t_i-1)m_i write H_i own five charge, W_i cross dyadic charge, u_i=D_i-H_i. By prior exact normalization (also elementary), T_i=2^W_i/5^u_i=f_i F_i, f_i=(1+5^(-t_i*m_i))/(1+5^(-m_i)). Each u_i>=0; for any subcollection product f_i>=5/6 and product F_i<2. With X=total binary five transfer and Y=total five-source dyadic transfer, Y=floor(X log2 5), sum_i W_i<=Y, hence 5^(sum u_i)<2^(Y+1)<=2*5^X<5^(X+1) and sum u_i<=X. For any selected antichains and signs of section 3 in these packets, (C) and H_i=H_Ui+H_Vi imply
  sum_i H_Vi + X >= sum_i L_i.
In particular for odd negative cut counts (or a flexible sign at precision T_i), sum_i H_Vi + X >= sum_i T_i, without a bound on the number of packets. A packet's own charge cannot be concentrated in hidden subtrees of high precision while leaving less than T_i-u_i five charge outside. For one positive five-height vertex per packet all own charge is in its subtree and T_i=h=H_i, so H_i<=u_i. Literal H2 has 8 not dividing e: base five exponent 1,2,4, intrinsic base five-charge 0,0,1, respectively (roots 3;13->7;313->157->79). If ALL nonbase intervals in a chain from dyadic base to e have at most one positive five-height row, e-X=sum H_i+H_base<=X+1, giving e<=2X+1 for that structural class. This is not an unconditional bound on e or X. Actual H2 can have many positive rows, and low-precision cuts or large outside charge; no assertion that all escape profiles satisfy the structural premise. Nor is there a bound on the number of binary charged roots.

## 6. Concurrent pure quotient result, independently replayed
While doing this work main gained Reports/pure-quotient-closure-20261209/PROOF.md and ledger d409e447216f8f422fe2cd0a587672333702c684. Its theorem, depending on prior zero-charge-quotient-rigidity, eliminates the last m=2^k q^j,t=q exceptional shape of pure binary odd quotients. Read proof and both supplied verifier sources. Reproduced its finite certificate independently in the current executed check.py using direct intercept/gcd and sets: modulus 60060, 3003 classes,2160 eligible,max S=250. Reviewed the mathematical high-tail bound and checked rational endpoint m=20; monotonic bound 1/384>3x for x=2^-m, m>=20 gives the same contradiction. This confirms the finite certificate and the new tail argument, not a separate reproof of every earlier dependency. Combined with prior m=1,2 results, pure quotients only (1,3),(1,5),(1,7),(2,3). With e>=2 earlier charged-root hull g>=3 has W(Q_(g,a/g))=0 if g<a; thus now a=g. Earlier charged-gcd-injectivity report reconstructs c and e from D on literal H2. Together these imply injectivity of the charged-root product D on literal H2, not only its earlier canonical representatives (paper dependency, no new Lean verification). Distinct fixed-e solutions in same dyadic layer now form a divisibility antichain, since their transfer X is equal and a proper odd multiple would have pure quotient. This is useful actual structural progress from the parallel research, separately credited. It does not bound D, or exclude incomparable a, or solve H2. Our new charged-quotient cut theorem is independent of that pure closure and applies when the local transfer grows.

## 7. Verification and limitations
Actual local Python 3 with SymPy 1.14.0, check.py run twice with identical stdout (cmp success). Output:
parallel_certificate 60060 3003 2160 250 PASS
residue_profiles 32076 noncentral_shifts 192456 sign_forcing 69627 parity_forcing 30780 direct_factor_forcing 1200
synthetic_cut_checks 1100 positive_precision 822 admissible_small_quotients 10 actual_cut_checks 152 positive_precision_quotient_inequalities 124
PASS
The synthetic forest test initially included nonprime label 1 and failed at valuation of zero; corrected generation to require leaf multiplier>=4 and reran both times. No failed count included. Synthetic integer-label controls not actual H2 witnesses; genuine small quotient forests need not be embeddable in E and no H2 witness claimed. The proof, not finite tests, establishes universal inequalities. Local SHA256 checker deb0ae5dfed3d4da88a7799170ba17b1b9b6d0e8d6e43ce1d9b79e22e402b3ab and stdout 76189c2608bc81192fc171ef83712aa866dcfc634653948c6c0fcd237436a029; Git blobs 9f2dbac6002da58865983e488cfc19cf7ef0b3a7,f231a2e779b58e2c1a1828ec16d8ddddd11903e8. No lean/lake command present; no new kernel, axiom or official checker acceptance, no official submission, old-fork or assignment change. Public #1052 and Formal Conjectures research-open rechecked. Prior literature reviews retained; no complete independent archive/literature reproof. Both unrestricted fixed-e and general unbounded-transfer branches OPEN; no absolute a cap, no progress percentage.
