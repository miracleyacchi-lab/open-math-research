# Mixed cyclotomic packets: selective-pairing bound on the largest index prime

2026-12-15 JST. Paper-level partial theorem and actually executed exact arithmetic regressions. No solution of H2, R2.H1, R2.H2 or original Erdős1052; no Lean/kernel/axiom verification or official submission. This removes the fixed complementary-index condition of packet-local-modal-charge-20261215. It does not bound leaf counts or nonmodal vertex counts unconditionally.

## 1. Setup and statements

Assume exact E: (2^a+1)(5^e+1)prod_{p in P}(p+1)=2^(a+1)5^e prod_P p, P distinct odd primes outside 5. Ordinary supply has multiplicity one, giving disjoint complete descending forests. Write a=b*u, b=2^v2(a), u odd. For d>1 dividing u, put R=rad(d), rho=omega(d), m=b*d/R, q=max prime divisor of d, c0=R/q, J=2^(rho-1), Q=Phi_{2d}(2^b)=Phi_{2R}(2^m). The latter equality follows by Mobius inversion. Let Q=5^c times its ordinary root product, X_Q=c+sum v5(p+1) in its complete packet forest.

Choose r distinct positive odd heights and compress constant pure unary stretches of those heights by x -> 2^(h ell)x+(1-2^(h ell))/(2^h-1). For L leaves and M compressed nodes the expansion count N<=prod_{i=1..L}(1+2M_i)<=(1+2M/L)^L, by the previous weighted cut-antichain/path-cover argument: a cut uses at most one node per path, at most two constant choices at each cut. Every term denominator contains at most L factors 2^h-1; its numerator is a signed 2,5-unit with 5-degree in [0,X_Q]. Pure compression preserves degree-group sums. Put s=Lr, B=prod_h(2^h-1)^L, H=bitlength(5^X_Q). Clearing denominators and expanding unused binomial factors gives BQ=sum_{i=1..n} z_i with n<=2^s N and oddpart(abs(z_i))<=5^X_Q. Retain indexed terms, including repetitions. Write weight(z)=floor(log2 oddpart(abs(z)))+popcount(oddpart(abs(z))), W=sum_i weight(z_i)<=(2H-1)n.

THEOREM:
q <= 2^(2s+2J-2) [N + 2*((2H-1)*N+1)/(m*c0)].                 (A)
No fixed complementary index, magnitudes of other index primes, m, chosen heights, or other-packet sizes. If m*c0>=4H, q<=2^(2s+2J-1) N. This includes the earlier prime-power bound at J=1,c0=1.

Also let C5(k) denote a nondecreasing finite bound on the absolute 5-valuation difference of two terms of a minimal vanishing sum of at most k signed rational {2,5}-units (ESS). Then
X_Q <= N C5(2^(s+J)*(N+1)).                                     (C)
Thus bounded rho,L,M,r imply bounded q and rad(d), and bounded X_Q, independently of all the prime values of d, their multiplicities, and the remaining parameters. No numeric height bound for C5 asserted.

## 2. Selective pairing: proof of (A)

Put U=prod_{c|R,mu(R/c)=+1}(1+2^(mc)), V=prod_{c|R,mu(R/c)=-1}(1+2^(mc)). Each contains J factors, Q=U/V. c0 is a negative index, R a positive one.

Choose p with p dividing 1+2^(m*c0), and among positive factors p dividing only 1+2^(mR). If c0=1 there is just one positive factor, and any prime dividing 1+2^m works. If c0>1 choose ordinary p dividing Phi_{2c0}(2^m). It exists: the cyclotomic factor >1 by the complex-root product; LTE and Mobius inversion give 5-valuation at most one, zero unless c0=5 because c0 is squarefree. At c0=5, Phi_10(2^m)=2^(4m)-2^(3m)+2^(2m)-2^m+1>5. Its ordinary divisor has ord_p(2^m)=2c0, since a smaller half-order t|c0 would place p both in 2^(mt)+1 and in Phi_{2c0}(2^m), giving p^2 dividing 2^(mc0)+1 and hence 2^a+1, impossible. Thus among c|R, p divides 1+2^(mc) exactly when c0|c, i.e. only c0 and R. In both cases gcd(p,2B)=1: the order of 2 modulo p is even, but every prime dividing 2^h-1 for selected odd h has odd order. This witness is guaranteed by actual ordinary supply, not a computational factor search.

In V sum_i z_i-BU=0 expand V's factors other than 1+2^(mc0). For each resulting term y keep just the pair (y,2^(mc0)y); there are n*2^(J-1) such pairs. Each pair sum is divisible by p. Expand BU into 2^(s+J) indexed signed dyadic target terms. Partition the whole equation into minimal vanishing blocks and connect both block members and members of each selected pair. Every connected component sums to zero, contains full pairs, and has its forest contribution divisible by p.

Use the elementary span lemma: max floor(log2 |x_i|)-min v2(|x_i|)<=sum weight(x_i)-2 for a minimal indexed vanishing integer sum. For signed powers of two merge two same-sign minimum-exponent terms and induct; for general integers, expand odd coefficients into binary tokens, split into minimal dyadic zero blocks and use connectivity of the original term groups and blocks. Their exponent interval lengths add. This is the previously proved binary-span-polynomial-20261215 lemma. Each connected component of the present graph consequently has v2 diameter at most
G=n*2^(J-1)*m*c0+2^J*(W+2^s).
The first term accounts for pair spans, the second bounds the total weight of all forest terms and target terms. Grouping ONLY the chosen factor is what removes dependence on the other prime values.

The target BU is a product of K=s+J binomials 2^t+epsilon, epsilon=+/-1, with distinguished height mR for 1+2^(mR). Sort the heights, retaining multiplicities. Starting with S=0, keep each next height t<=S+G and increase S by t, stopping at the first failure. After k kept heights S<=(2^k-1)G; any kept height <=2^(K-1)G. Let E be the total sum of heights. Terms whose deficits from E use only kept heights have exponents in [E-S,E] and sum 2^(E-S)prod_kept(2^t+epsilon); all other target terms have exponent <E-S-G. This is an indexed statement, allowing coincident exponents.

If mR>2^(K-1)G, the distinguished factor is omitted. The top target sum is coprime to p. The union of connected components meeting those top target terms cannot contain any other target term by the diameter bound. Its forest sum is divisible by p and its target sum is not, contradicting its zero sum. Hence mR<=2^(s+J-1)G. Divide by m*c0 and substitute n<=2^s N, W<=(2H-1)n to get (A).

## 3. Charge rigidity for arbitrary mixed index: proof of (C)

ESS (Annals 155 (2002),807-836) gives the finite constant C5: normalize a minimal block by one term and use the nondegenerate equation in a finite-rank product group. In the expanded equation V sum z_i-BU=0 at most 2^(s+J)(N+1) terms occur, independently of all index-prime values. Each forest term's 5-degree is unchanged by multiplication with the dyadic factors, and each target term has degree zero.

For the original uncompressed ordinary forest let A=5^c prod_p 2^h_p5^w_p be its leading term. A cut antichain I contributes (-1)^|I| A/prod_{v in I} D_v, D_v the complete subtree multiplier product, D_v=p_v F(T_v)>=p_v+1. Z=sum 1/D_v<ln2 since forest abundance<2. The total negative magnitude is bounded by A*sinh Z<3A/4, using all subsets rather than just antichains. Every upper 5-degree slice contains A and is positive. Pure compression and multiplication by positive B,V preserve grouped degree sums, even with signed dyadic expansion. List the distinct degrees including zero, 0=d_0<...<d_l=X_Q, l<=N. A gap exceeding C5(2^(s+J)(N+1)) would separate every minimal block into low or high degrees, so the high slice would sum to zero, contradiction. Summing gaps proves (C). In particular the full radical is bounded for fixed rho,L,M,r; the earlier fixed v premise is not needed. For d=1 the same charge argument applies directly to B(2^b+1), with at most 2^s(N+2) terms, without a prime-index assertion.

## 4. Simultaneous complexity cost over all mixed packets

Within each packet, mark leaves, branches and at most two labels not 1 mod3. In each remaining unary block choose one pure odd height per class 1,3 mod4 and mark R_Q other unary rows. After the first row of an unmarked segment, residues mod5 are 1,2,3. For h=1 mod4 the transitions are 1->1,2->3, and for h=3 mod4 they are 1->2,3->3. At most five constant runs per segment including the first row. As in modal-compression-polynomial-20261215, r<=4L+4 and M<=6(2L+R_Q+2).

Suppose global binary L2<=L0 and X<=X0. Every nonbase packet has an ordinary factor by the same LTE/Mobius argument (for d>1 the only possible nonzero 5-valuation is one at 5-power indices, whose value>5). Thus tau(u)-1<=L0 and 2^rho<=L0+1. Let H0=bitlength(5^X0), C0=(4H0+1)*2^(8L0(L0+1)+L0).
For every packet d|u that contains the largest prime q of u, (A) gives q<=C0*(1+2M_Q/L_Q)^L_Q. Write k=v_q(u), v=u/q^k, t=k*tau(v); exactly t packets contain q. L',M',R' denote the sums of their local leaf, compressed-node and nonmodal counts. If q>C0, summing logs and applying weighted concavity gives
t ln(q/C0)<=L' ln(1+2M'/L').
Using M'<=6(2L'+R'+2t),
R'>=(L'/12)*((q/C0)^(t/L')-1)-2L'-2t
   >=(L0/12)*((q/C0)^(t/L0)-1)-2L0-2t.                       (D)
The last step uses that x*(exp(A/x)-1) decreases for positive A,x. This charges ALL mixed packets containing q, not only prime-power layers. By (A),(C), with global L2 bounded, even when X is unbounded a q-divergent sequence cannot contain such a packet with bounded R_Q. These are necessary growth conditions, not upper bounds on R_Q.

For the full binary numerator Q=2^a+1 the charge-slice argument applied directly to BQ gives X<=N*C5(2^s(N+2)). Consequently bounded binary leaves and nonmodal count alone (two chosen modes per unary block, no bounded X assumption) give bounded X, then bounded a by the previous modal-compression-polynomial theorem. No five-source complexity assumption. This conditional result does not prove the uniform count bounds.

## 5. Executed verification and limitations

Actual local check.py twice, outputs identical by cmp:
{"actual_charge_slices":5,"cyclotomic_identities":76,"known_binary_packets":3,"paired_graph_equations":29,"paired_groups":1625,"primitive_witnesses":76,"protected_top_clusters":39,"synthetic_without_small_witness":24,"top_clusters":1200,"zero_components":288}
PASS: finite exact arithmetic controls only; no H2 proof or witness claimed.
100 synthetic profiles tested (76 small modulus witnesses, 24 with none found in test range). No such search is used to prove witness existence. Zero-component carrying regression is not an exhaustive minimal-zero-block search. An initial recursive child expansion called the child multiple times inside a list comprehension; fixed to compute it once and then take Cartesian product, followed by two matching PASS runs.
SHA256 check.py b4f16adff77009619786084cdec52a775567a8330f7fc1d4ae74b53e576bc004; check.log 12d759c7c6eb2723c5bae830f8080ec6200f3f52f8853cc552b96788984982f8. Full local proof and checker in user archive erdos1052_mixed_packet_20261215.zip; local proof SHA256 21dddc38c1bd4ad7beb0b6df785396232108f20b70b86cc197c148108ea6817e.

Sources: exact H2 and R2 children inspected, open 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; original https://www.erdosproblems.com/history/1052 . ESS https://annals.math.princeton.edu/2002/155-3/p04 DOI 10.2307/3062133. Prior binary-span-polynomial-20261215, modal-compression-polynomial-20261215, packet-local-modal-charge-20261215, local-charge-dominant-antichain-20261215, prime-index-root-mass-20261215, charged-denominator-fibers, fixed-e-compressed-cone, rare-multiplier-dispersion and related reports selectively reviewed; no comprehensive archive/nonpublic audit or priority claim. No unproved 3-Higgs assertion. The initial objective of a uniform nonmodal-count upper bound remains unmet. No Lean/Lake available locally, no official closure. This is an additive immutable report, not an overwrite of the shared ledger.
