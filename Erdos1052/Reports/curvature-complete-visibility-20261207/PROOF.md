# Second-order curvature, pure joint lattice gap, and complete root recovery
2026-12-07 JST. New mathematical partial results with an executed exact finite certificate and analytic all-size tail. The literal H2 and original Erdos 1052 remain OPEN. Start main ed3741841196fa3acf1520eb2624d465b0ca8a50; ledger d5b43b215b30998297e91b270b92f129842f6d71. Target unchanged (blob b9ea54b770ec502f2dc5884bfa3e4178546b9985), all filters and both e parities retained. No assumed upper bound on exponents, total charge, forest size, or denominator.

## 1. Intrinsic first and second derivative increments

Let S be any finite genuine complete ordinary-prime forest: distinct prime labels outside {2,5}, complete rows p+1=2^h_p 5^w_p prod_child q, h>=1,w>=0, unique ordinary supply. The child labels are smaller than the parent. Pure means every w=0. For a subtree T_p let H_p,W_p be total row charges, and F(S)=prod_(v in S)(1+1/v). Then p F(T_p)=2^H_p 5^W_p by cancellation.

Use the actual recursive polynomial P_p(z,u)=z^h_p u^w_p prod_child P_q(z,u)-1, with P_p(2,5)=p. For z>=2, u=5 let D_z=z*d/dz, L_p=D_z log P_p, Z_p=L_p-H_p, and K_p=-D_z^2 log P_p. Unless explicitly variable, all derivative quantities are at (2,5). The forest Z,K are sums over roots. For b_p=1+1/p at the evaluation point, differentiation of the actual recursion yields
 L_p=b_p(h_p+sum_child L_q).
 Z_p=C_p+(H_p+C_p)/p, C_p=sum_child Z_q.
 K_p=b_p sum_child K_q + L_p^2/(p+1).
The last formula follows by differentiating the variable b_p(z)=1+1/P_p(z,5), using D_z b_p=-L_p/P_p. In particular K_p>0, and
 Z(S)=sum_(v in S) delta_v, delta_v=(H_v+C_v)/v,
 K(S)=sum_(v in S) gamma_v, gamma_v=(sum_child K_q)/v+L_v^2/(v+1).
All increments are positive and intrinsic to their complete subtrees. For S_{<=R}, a downward-closed cut, differences of these forest invariants are exactly sums of the increments at omitted vertices.

Expanding the K recursion also gives
 K(S)=sum_(v in S) [L_v^2/(v+1)] prod_(strict ancestors t of v)(1+1/t).
The ancestor product is <2: including v, the product is <=(v+1)/(v-1+2^-k)<=(v+1)/(v-1)<=2 by the telescope for p_i>=2^i(v-1)+1 along an upward path of length k. This is the same elementary path bound used for the first derivative. Hence K(S)<2 sum_v L_v^2/(v+1) for nonempty S.

## 2. Uniform bounds and explicit infinite tails

A selected-child path partition is formed by selecting one child at each nonleaf; it gives disjoint ascending paths beginning at distinct genuine leaves. Each path has at most one ordinary label in shell (2^j,2^(j+1)] by p_next>=2p-1. Its initial leaf satisfies ell+1<=2^(j+1), so h_ell+2w_ell<=j+1. A pure leaf other than3 has an odd PRIME exponent h>=3 in ell=2^h-1. Thus the number of possible pure paths meeting shell j is <=floor(j/2)+1. For pure 3-free S, F(S)<=3/2 and Z(S)<52/27 follow by the path bound from the complete geometric sums of the odd leaf exponents (pure-derivative-gap-20261207, sections1-2). The same path bounds for arbitrary pure S add at most a factor2 to F and at most3 to the Z upper bound for the possible leaf3. Consequently F(S)<=3, Z(S)<133/27<5 for nonempty pure S. Empty case immediate.

For p in shell j of a pure forest, 2^H_p=pF(T_p)<2^(j+3), hence H_p<=j+2 and L_p<j+7. The strict ancestor bound gives
 K(S)<sum_(j>=1)(j+2)(j+7)^2 2^-j=374.
Use C_p<5 and child curvature sum<374 in the intrinsic increments:
 delta_p<(j+7)/2^j,
 gamma_p<[(j+7)^2+374]/2^j.
Therefore, for any pure S and integer m>=1,
 0<=Z(S)-Z(S_{<=2^m})<=T_Z(m)=(m^2+11m+26)/2^m,
 0<=K(S)-K(S_{<=2^m})<=T_K(m)=(m^3+19m^2+492m+1358)/2^m.
For empty tails the nonstrict form is used. These are full infinite series, not assumed label bounds.

For arbitrary mixed genuine S, the complete smooth leaf grid gives F(S)<16, Z(S)<197/24<9 (previous report section1; path log bound 55/24 and log2>2/3). Every leaf has ell+1=2^h5^w, h+2w<=j+1 if its path meets shell j; the count is at most (j+2)^2. Thus H_p<=j+4 and L_p<j+13, and
 K(S)<2 sum_(j>=1)(j+2)^2(j+13)^2 2^-j=9656.
As above the tails are bounded by
 V_Z(m)=(2m^3+40m^2+198m+344)/2^m,
 V_K(m)=(2m^4+68m^3+20082m^2+119184m+217936)/2^m.
The second identity sums (j+2)^2*((j+13)^2+9656)*2^-j. Every constant follows from the exact moments sum_(i>=0) i^k/2^i=(2,2,6,26,150) for k=0..4, or the shifted geometric series. All moment evaluations are also checked in verify.py. At m=40, V_Z=25033/137438953472 < 2^-21, V_K=2911781/68719476736 < 1/16. No F<2 or exact E assumption in these mixed bounds.

## 3. Exact all-size joint gap for pure forests

The stronger unconditional extension of the previous pure scalar gap at positive integers is false: the genuine disjoint pure forests with roots [12474367,3995647,4194271,1048573] and [190753,1685503,15990781,524221,16777183] have Z respectively approximately 1.0000008197774664 and 1.9999992348536806, both within 2^-20 of their target. Exact fractions in verification.json. They are not H2 examples, and do not show any exact integral Z.

The new theorem is the JOINT gap: for any pure genuine complete forest S,
 |Z(S)-t|<=2^-20, t a positive integer => dist(K(S),Z_integers)>1/8.
In particular no nonempty pure S has both Z and K integral. Proof: Z<5, with a margin 5-133/27=2/27, so only t=1,2,3,4 need checking. Take the low prefix R=2^30. Its Z must be in [t-2^-20-T_Z(30),t+2^-20], and full K is in [K_low,K_low+T_K(30)], with T_Z=157/134217728 and T_K=30109/536870912. The following exact finite certificate excludes all joint bands.

Generate all pure local complete prime trees <=R, retaining label mask, charges and exact Z,K. For each disjoint child-root set with product J, try every integer h>=1 with p=2^h J-1<=R; if 3 does not divide J then restrict the parity of h by p+1=2 mod3, except the separately inserted prime3. If 3 divides J either parity is allowed. Check primality by complete trial division through sqrt(R). Start from leaves; settle candidate labels in increasing order by min heap; every disjoint child set is generated when its greatest child is settled. Strict descent and unique factorization prove exhaustiveness and uniqueness. This is the previous generator, not a fresh independent primality method. It returns 6225 genuine trees, 41496 candidate row tests. Separate SPF factorization enumeration through2^18 agrees on all346 smaller trees and their children,H,Z. For ALL6225 trees, exact coefficient construction of P_p(z,5) gives independently
 Z_p=2P'_p(2,5)/p-H_p,
 K_p=(2P'_p(2,5)/p)^2-(2P'_p(2,5)+4P''_p(2,5))/p;
both agree with the recurrences. Here primes in P denote derivatives with respect to z only. Denominator checks also pass on each tree.

Group possible roots by their least leaf, giving sizes 5608,507,90,4,7,6,3 for leaves 3,7,31,127,8191,131071,524287. Enumerate at most one root tree per group, rejecting intersecting label masks. This covers every genuine low forest, including cuts from arbitrarily large forests. Use exact integer floors/ceilings of 10^18 Z_p to safely bound sums; prune if lower sum exceeds upper target or upper sum plus sum of maxima of remaining groups is below lower target. Every surviving terminal Z value checked exactly by Fraction, then compute exact K. For each possible nearby integer j check the distance of j to [K_low,K_low+T_K]. The finite integer ranges floor(K_low) through ceil(K_low+T_K) include every nearest integer to that interval. The candidates for t=1,2,3,4 respectively are 77,671,0,0. Among those at t=1,2, the smallest certified distances to any integer are about0.16227725637473175 and0.1883845945369523, both rigorously >1/8 by exact comparisons. No joint hit. This proves the all-size theorem from the complete prefix plus the proven infinite tails. It is not finite testing of H2 exponents.

## 4. Mixed forest consequence: a bounded charged vertex

In any genuine nonempty mixed or pure forest, if Z is integral and K is integral then a charged vertex v<=2^40 must exist. More generally if dist(Z,positive integers)<=2^-21 and dist(K,integers)<=1/16, the same conclusion follows. If every v<=2^40 were uncharged, the low prefix would be pure. Its Z is within 2^-20 of the indicated positive integer and its K is within1/8 of the indicated integer by V_Z,V_K at40. Contradiction to section3. All charges and labels above the cutoff are allowed; the cutoff is an analytic error control, not a presumed bound on a or e. In particular for U(S)=sum_root (5 P_{p,u}(2,5)/p-W_p), the prior positive path formula gives U>=w_v/v>=2^-40 whenever such a charge exists. Thus for U<2^-40 no joint near-integer condition is possible.

## 5. All roots detected, with explicit multiplicities

For any pure tree rooted at p, reduction modulo p of the actual polynomial P_p(z,5) has a zero at z=2 of multiplicity at most two. Indeed if P'_p(2,5) and P''_p(2,5) both divisible by p, the displayed exact Z_p,K_p are both integral, contradicting section3. If Z_p is integral, then P'_p(2,5)=0 mod p and the residue r of 4P''_p(2,5) modulo p satisfies min(r,p-r)>p/8 by the joint gap and the displayed expression for K_p. (Because p is odd, multiplication by2 or4 is a unit modulo p.) There is no exception for a 3-containing tree, regardless of its depth.

For every charged tree, the previous derivative-denominator theorem gives U_p=k_p/p with 0<k_p/p<39/100<1 and integer k_p. The weaker 45/56<1 from that report already suffices. Consequently p does not divide P_{p,u}(2,5) and U_p has reduced denominator p. For the forest root product A_S(z,u), R_S=A_S(2,5)=prod_root p, these facts imply
 gcd(R_S, A_{S,z}(2,5), A_{S,u}(2,5), A_{S,zz}(2,5))=1.
At p only its own root factor vanishes modulo p; if first z derivative vanishes there, the second z derivative reduces to the corresponding root derivative times the nonzero other root product. This also shows why derivative order at most two is sufficient on every root, rather than merely having an exceptional finite set.

There is an exact single rational invariant giving complete recovery. Set
 Xi(S)=K(S)+U(S)^3, J=den(Xi) in lowest terms.
Let D be the product of charged roots; V the product of pure roots with nonintegral Z_p; T the product of pure roots with integral Z_p. The sets are pairwise disjoint. The exact identity is
 J=D^3 V^2 T.
Proof: K_p=L_p^2-(2P'_p+4P''_p)/p has denominator dividing p^2. For a pure root with noninteger Z_p, L_p has a genuine simple p pole, so K_p has a double p pole (the remaining term has denominator at most p). At a pure root with integral Z_p, section3 makes K_p nonintegral and its denominator is precisely p. At a charged root U has a genuine simple p pole (distinct root prime denominators cannot cancel), so U^3 has a triple p pole that cannot be canceled by K. At a pure root U has no p pole. All contributions of different roots are p-integral. This proves exact multiplicities, not just an inequality. The empty forest has J=1. In particular R_S divides J and J divides R_S^3. The denominator alone recovers the set of ALL root primes and, by the intrinsic complete p+1 factorizations, the entire forest. There are no invisible exceptions, unlike the earlier first-derivative scalar or Z+U^2 construction. Also 0<=Xi<9657. Bounded real Xi does not mean bounded J.

## 6. Application to exact E and the unbounded-exponent gap

For exact E and ordinary forest P, the ordinary true roots have product R=(2^a+1)(5^e+1)/(2*5^c), c=v5(2^a+1). Source smooth factors 2 and5 are excluded from the ordinary roots. Every ordinary source factor is squarefree by valuation one. Exact budget H(P)=a,W(P)=e-c, from the valuations at 2 and5. Thus the denominator J above, by recovering P, also determines a,e and the entire n=2^a5^e prod_P p, with no finite exceptional list. This is an injective encoding, not a finiteness proof. The previous elementary c<=2 follows because a=2s odd s if c>0, c=1+v5(s) by LTE; if 25|s, both41 and101 divide 2^50+1 and then 2^a+1, both successors supply3, impossible. In particular J>=R>(2^a5^e)/50. For a>=10,e>=41, F(P)>5/3, log F(P)>1/2. By the positive K recurrence/path expansion,
 K(P)>=sum_v 1/(v+1)>=(3/4)sum_v 1/v>3/8.
Hence num(Xi)>3J/8>3*2^a5^e/400. This is a necessary exponential LOWER bound on numerator, not the missing upper bound.

For the binary forest D2 let U_2=N/D in lowest terms and B=den(K(D2)). If any true root p is absent from B, then K_p integer (other roots have denominators coprime to p), and Z_p must also be integral by the double-pole observation. Section4 supplies an actual charged vertex v<=2^40. By the previous exact path numerator, r=A_v v-B_v, k_r>=w_v A_v, N>=k_r D/r>=D/v, so D<=2^40 N. Thus for ALL positive exponents in exact E,
  (2^a+1)/5^c divides B OR D<=2^40 N.
No restriction on 3-depth or a parity. The prior charged-order-quadratic theorem on literal H2 gives a*2^v2(a)<=max(100,(D-1)^2/4); therefore
 a*2^v2(a)>max(100,2^78 N^2) => (2^a+1)/5^c divides B.
Consequently an escaping bounded-N sequence must have B growing at least exponentially in a, not just some unspecified unbounded denominator. It is not a contradiction because no bound for B is proved. In particular this does not exclude general composite binary sources or the unbounded N case. The current work removes arithmetic visibility exceptions and establishes quantitative derivative restrictions, but does not close the source-completion problem.

## 7. Continuity, verification, limitations

Read and compared current ledger, pure-derivative-gap-20261207/PROOF.md, prior derivative-denominator, signed-numerator-cores, global-derivative-numerator, binary-derivative-visibility and anchor results. The previous generator is reused, and the new curvature recurrence and tail estimates are independently derived above. This is a targeted comparison, not full reproof of the archive or worldwide literature priority. Public original problem https://www.erdosproblems.com/1052 retrieved indexed OPEN; formal statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean still research open in retrieved source. No new external analytic theorem.

The executed standard-library verifier is available in local current-turn file verify.py, SHA256 73c76d948c40e9fefd653dbb7ff4bd439bb7bfb11c677780b2e310b999c47dbf; actual verification.json SHA256 3b5c07c54aeffecf7dd1bb7316d89c5284c5335f96666335b83f9531937952c1. Final two runs byte-identical. 6225 pure trees, 6225 direct-coefficient comparisons, 6225 denominator tests, independent SPF generation through2^18 (346 trees). Joint finite candidates77,671,0,0; zero joint hits; margins and infinite tails exact. No claimed new independent external reviewer, no Lean run, no official submission, no H2 witness. The full theorem uses the exact finite certificate plus the all-size analytic bounds. No uniform upper bound for a,e,X,N,D,B,J or num(Xi); no complete solution or percentage increase. No change to official submission, assignment, automation, or old repository.
