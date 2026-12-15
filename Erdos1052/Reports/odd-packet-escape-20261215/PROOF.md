# Odd-index all-packet charge and packetwise infinite-ray obstruction
2026-12-15 JST. All-size elementary paper-level continuation of odd-transfer-coloring/DEFICIT.md. No unconditional upper bound on X or a, no Lean kernel check, no official H2 closure. The theorem strengthens actual charge requirements for all odd-index packets and localizes bounded-X escape to MULTIPLE infinite rays separately inside every escaping packet.

## 1. Setting
In the assigned H2 odd-a stratum write n=2^a 5^e prod_P p, P distinct ordinary odd primes outside 5. The unitary-perfect identity is
 (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.
Every ordinary prime has a unique supplier; its children are the ordinary prime factors of p+1, each once, strictly smaller than p. The binary numerator is 5-free (a odd), squarefree, and directly supplies 3. Every other ordinary label is 1 mod 3, since a label 2 mod 3 would supply 3 a second time. The binary complete forest has F2=(5^X/2^Y)/(1+2^-a)<2, where X is its sum of five charges, Y the five-side dyadic height. For every d|a define
 Q_d=Phi_(2d)(2), E_d=phi(d), f_d=Q_d/2^E_d,
 F_d=prod_(ordinary rows in the complete Q_d forest)(1+1/p),
 H_d=sum h_p, W_d=sum w_p.
The cyclotomic factorization 2^a+1=prod_(d|a) Q_d gives pairwise disjoint complete forests; all Q_d are odd and 5-free. Telescoping gives
 Q_d F_d=2^H_d 5^W_d.
The Q_1 forest is precisely the actual root 3, with F_1=4/3, H_1=2, W_1=0. Consequently
 prod_(d|a,d>1) F_d <3/2,  sum_(d|a,d>1) W_d=X.       (1)
All nontrivial packets have nonempty support (for d odd>1, the normalization below, or classical cyclotomic factorization, gives Q_d>1). For every odd q prime dividing a, (2^q+1)/3 is q mod 3; if q=3 there is repeated 3, if q=2 mod 3 this odd 5-free quotient supplies a prime 2 mod 3, impossible. Also q=7 forces true root 43 and path 43->11->3, a second supply. Thus q>=13. These elementary deductions suffice here, without needing the prior q>100 certificate.

## 2. Pure 3-free abundance cap (self-contained)
A pure packet has W_d=0. Its rows have h odd, and its leaves are distinct Mersenne primes 2^h-1, h odd prime. No 3 occurs. Choose one child per nonleaf to partition into disjoint ascending paths starting at distinct leaves. For any path starting at p its product is <=U(p)=(p+1)/(p-1), since each next label >=2p-1 and the geometric comparison telescopes. If two consecutive labels q,p are 1 mod3 the effective multiplier (p+1)/q is even, 2 mod3, hence either 2 or >=8. Let f(p)=(p+1)/p in THIS paragraph only.
- From leaf 7 first parent 13 or >=55. From 13 parent >=103 (25 composite); if not 103 then >=181. From 103 parent >=823 (205 composite). Exact comparison of these alternatives, allowing a path to stop anywhere, gives cap E7=f(7)f(13)f(103)U(823)=512/411.
- From leaf 31 first parent 61 or >=247; from 61 parent >=487 (121 composite). Cap E31=f(31)f(61)U(487)=256/243.
- From leaf 127 first parent >=1015 (253 composite). Cap E127=f(127)U(1015)=512/507.
Every remaining leaf has odd h>=13, since 2^11-1=23*89. Sum of path increments 2^(1-h) for these possible exponents is 1/3072; their product caps <=3072/3071. Multiplying even if some leaves are absent only enlarges the cap. Thus for any pure nontrivial binary packet
 F_d <= C=68719476736/51833987127 <4/3.                 (2)
This is the pure-no-3 bound also used in signed-pure-obstruction, rederived to make the present proof independent of that report. The exact path alternative comparisons are in check.py.

## 3. Every packet is charged, twice for squarefree d
For odd d|a, the Möbius formula gives
 f_d=prod_(k|d) (1+2^-k)^mu(d/k).
Put c=d/rad(d), so all nonzero Möbius terms have k=c*j for j|rad(d). For any set of positive increments t_i with sum S<1, a signed product prod(1+t_i)^(+/-1) lies in [1-S,1/(1-S)] (elementary product bound).
If d is squarefree >1, set lambda=(3/2)^mu(d) and eta=1/4096. All terms except k=1 have k>=13, so their increments sum <=2^-12=eta. Hence
 lambda(1-eta) <= f_d <= lambda/(1-eta).               (3)
With z=H_d-E_d an integer, F_d=2^z 5^W_d/f_d. If W_d=0 and lambda=3/2, F_d>1 forces z>=1, so F_d>= (4/3)(1-eta)>C. For lambda=2/3, z>=0 and F_d>=(3/2)(1-eta)>C. Both contradict (2).
If W_d=1 and lambda=3/2, F_d>1 forces z>=-1 (5/(4f_d)<1); thus F_d>=(5/3)(1-eta)>3/2. If lambda=2/3, z>=-2 (5/(8f_d)<1), giving F_d>=(15/8)(1-eta)>3/2. Both contradict (1). Therefore W_d>=2 for every nontrivial squarefree d.

If d is not squarefree, c>=13 is odd. Put x=2^-c, eps=mu(rad(d)). Then f_d=(1+x)^eps P where 1-S<=P<=1/(1-S), S<=x^3/(1-x^2)<2x^3, by summing all odd multiples >=3c. For eps=1 this gives 1<f_d<4/3, using x<=1/8. If W_d=0, F_d=2^z/f_d>1 then z>=1, F_d>3/2, impossible.
For eps=-1, 1/2<f_d<1, so W_d=0 and 1<F_d<3/2 force z=0. Then
 1/(1-2x/3)< (1+x)(1-S) <= F_d <= (1+x)/(1-S)<1/(1-x).
The strict left inequality follows from (1+x)(1-2x^3)(1-2x/3)>1 for 0<x<=1/8 (its difference is >=x[1/3-2x/3-2x^2-2x^3]>0); the right follows from S<x^2. Each pure leaf must have h>c because its own factor is 1/(1-2^-h), and h odd implies h>=c+2. But all such leaves together with their paths give F_d<=1/(1-2x/3) by summing 2^(1-h) over odd h>=c+2. Contradiction. So W_d>=1 for every nonsquarefree packet.

Let T=tau(a), r=omega(a). Number of nontrivial squarefree packets is 2^r-1, nonsquarefree T-2^r. By (1):
 X >= T+2^r-2.                                        (4)
No cutoff on a, index divisor, number of vertices or X. In particular T is bounded explicitly for fixed X. This strengthens the all-size charge-per-packet assertion, not the earlier asymptotic subpower divisor theorem in every regime.

## 4. Additional exact low-charge count
For nonsquarefree d the same product bound gives (3) with lambda=1, since k>=c>=13. For squarefree use its two lambdas. For positive integer w and lambda in {1,3/2,2/3}, let rho(w,lambda) be the unique rational 2^z 5^w/lambda in [1,2). For any K with max_(1<=w<=K,lambda) rho/2 <1-eta and min rho*(1-eta)>1, a packet with W_d=w<=K must have 2^z 5^w/lambda>=rho(w,lambda): any smaller representative would be <=rho/2<1-eta, inconsistent with F_d>1 and f_d/lambda>=1-eta. Hence its F_d>=B_K=(1-eta)min rho. If B_K^(m+1)>=3/2, at most m such packets exist by (1). Every remaining packet costs at least K+1; every low packet costs at least 1. With N=T-1,
 X >= (K+1)N-Km.                                     (5)
Exact rational certificate:
 K=15: B=4265625/4194304, m=24, X>=16N-360.
 K=32: m=42, X>=33N-1344.
 K=100: m=198, X>=101N-19800.
These are usable absolute count bounds on low-charge packets, not an absolute X upper bound.

## 5. Every escaping packet has an exact rational, nonunit limit
Assume a sequence of actual odd-a solutions with FIXED X and a_j->infinity. By (4) pass to a subsequence with fixed number r of distinct index primes and fixed positive exponent pattern, writing a_j=a0*v_j, where a0 is the product of all index prime powers whose primes stabilize to fixed values; each prime in v_j tends to infinity. This subsequence exists by ordering index primes, fixing the bounded multiplicities, and for each prime sequence taking a constant subsequence or one tending to infinity. At least one prime tends to infinity, so v_j>1 eventually. Allow a0=1.

Each divisor can now be tracked by a fixed exponent vector. A stable packet index is c|a0, and an escaping index is d_j=c*b_j with c|a0 fixed and b_j|v_j, b_j>1. There are exactly tau(a)-tau(a0) escaping packets, with tau(a) constant along the sequence.
For each tracked packet, W_d is bounded by X, so take a subsequence making it constant, W. The integer z=H_d-E_d is also bounded since F_d in [1,2), f_d in [1/2,2], and 2^z5^W=f_d F_d. Take it constant too, simultaneously for the finitely many packets. The normalization has limit
 lambda_* = 1                          if b_j not squarefree,
 lambda_* = f_c^mu(b_j)                if b_j squarefree.
Indeed only terms k|c in the Möbius product can stay bounded; when b_j is not squarefree their Möbius exponents vanish; otherwise they are mu(b_j)mu(c/k). All remaining indices k tend to infinity. Their count is bounded by T. In particular the limit of each escaping packet's abundance is the exact rational
 L_d=2^z5^W/lambda_* .                                 (6)
Since f_c is 5-free and W>=1, v5(L_d)=W>0, so L_d!=1.

Take a further diagonal subsequence, across ordinary prime labels, so each prime is either eventually absent from the binary forest, or eventually belongs to a fixed tracked packet. Membership supplies all intrinsic descendants in the same packet, and no two parents can supply the same child. The resulting limiting packet forest may have infinite size but all its vertices have finite descending complete subtrees. Its abundance equals L_d, not merely a lower bound: for cutoff B, the actual rows above B have uniform abundance tail tending to 1 independently of j. Indeed partition them into ascending paths. Starts attached to known rows consume distinct roots of the <=B induced forest, numbering at most its leaves <=(X+1)floor(log2(B+1)), since every leaf is 2^h5^w-1 with w<=X. Remaining starts are smooth leaves >B. The reciprocal increments sum <=[2(X+1)floor(log2(B+1))+4(X+1)]/(B-1), by the geometric estimate of DEFICIT.md Section 4. Its reciprocal 1/(1-sum) bounds the tail for B large. Apply this to the whole binary forest, hence also any packet, and use stabilized membership below B. This proves equality of the infinite product to (6). The total own five charge of each limit forest is <=W; it need not equal W because a charged prime may escape to infinity.

No escaping limit packet can be finite. If finite and nonempty, its abundance is 2^H'5^W'/A where A is its finite active-root product >1 and consists of ordinary primes outside 2,5. It has odd denominator exactly A, by unique supply and telescoping. When b_j is not squarefree, L_d has no such denominator. When b_j is squarefree, any ordinary denominator prime of L_d lies in Q_c=Phi_(2c)(2), whose roots already belong to a STABLE packet, disjoint from this escaping one in every actual solution and in the limit. Thus A cannot divide the ordinary denominator of L_d. Empty forest has abundance 1, also impossible. Therefore every escaping limit packet is infinite.

## 6. Rational-return obstruction for an infinite pure unary prime ray
Let p_0,p_1,... be strictly increasing ordinary primes with p_i=2^h_i p_(i-1)-1, h_i>=1. Set s_i=sum_(k<=i) h_k, theta=sum_(i>=1) 2^(-s_i), alpha=p_0-theta. Then 0<theta<=1, alpha>=p_0-1>0; p_i/2^s_i tends to alpha and the ray abundance excluding p_0 is p_0/alpha by telescoping.
Claim: alpha, and hence this ray abundance, is irrational. Suppose theta rational. Rebase at p_j, choosing s_j strictly greater than the exponent of 2 in the reduced denominator of theta. The remaining theta_j = 2^s_j theta - sum_(i<=j)2^(s_j-s_i) has odd reduced denominator d and positive odd numerator r: first term has even numerator over an odd denominator, second is odd because of its final term 1. Also 0<theta_j<=1. Take J=ord_(d*p_j)(2), so d*p_j divides 2^J-1. The integer V=(2^J-1)*theta_j is odd and divisible by p_j. If theta_j<1 it is nondyadic, and floor(2^J theta_j)=V; hence the first J binary digits represent V (no expansion ambiguity). If theta_j=1, all remaining digits are 1, again the first J digits give V=2^J-1. V odd means a 1 at position J, i.e. an actual ray vertex at cumulative height J after p_j. Its actual label is 2^J*p_j - V, by the affine recurrence. This is a nontrivial multiple of p_j, contradiction. Thus no infinite pure unary prime ray can have rational abundance. The odd-numerator rebasing step is essential; we do not assume arbitrary rational binary expansions have an odd numerator initially. This extends the earlier finite affine-block prime-return reasoning to infinite rays without any source-context bound.

## 7. Multi-ray escape theorem (packetwise, not just global)
A limit packet with finitely many leaves has only finitely many vertices with >=2 ordinary children: increasing-label insertion starts a component at a leaf and reduces the active component count by at least one at each genuine merge, so at most number_of_leaves-1 merges. Only finitely many rows have positive w because charge <=X. Beyond all these vertices and leaves every further vertex is pure unary. With finitely many active roots at that cutoff, the infinite remainder consists of finitely many disjoint rays and possibly finite continuations. Absorb all finite continuations into the finite part. If exactly one infinite ray remains, its abundance is L_d divided by a finite rational product, rational, contradicting Section 6. A finite limit was already excluded.
Consequently EVERY escaping cyclotomic packet has either infinitely many leaves, or at least TWO separate infinite pure unary rays. This is stronger than requiring two escaping paths somewhere in the whole binary forest; the disjoint packet ownership is indispensable. No claim is made that the product of two irrational ray factors is necessarily irrational.

If the original family has a uniform total binary leaf bound B_leaf, then all its limit packets have finitely many leaves. Stable packet forests are fixed, with ell0 leaves in total (at least one, root 3). The distinct rays in each escaping packet end at distinct finite leaves, since the merging has stopped before the tails. Every finite set of limit leaves belongs to actual forests eventually under stabilized membership. Thus the necessary inequality for an unbounded-a fixed-X family is
 B_leaf >= ell0 + 2(tau(a)-tau(a0)).
In particular B_leaf<=2 rules out all such escape; B_leaf<=3 forces a0=1 and tau(a)=2 (a prime), if escape is to occur. This is a structural conditional consequence, not an assertion of bounded leaf count. The multiple-ray and unlimited-leaf cases remain genuinely open. The proof also does not touch X->infinity.

## 8. Verification and sources
Run python3 check.py. Two byte-identical executions verify all finite rational inequalities for the three caps, squarefree W=0,1, the low-charge counts through W=100, 535 exact rational digit prime-return controls, and 75 exact small cyclotomic normalization identities. These controls are NOT primality/exponent searches and do not replace the universal proofs.
- Official assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Preceding report (finite prefix and uniform tail): https://github.com/miracleyacchi-lab/open-math-research/blob/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215/DEFICIT.md
- Prior relevant reports locally checked: binary_global_charge/PROOF.md (normalizations and pure odd-height gap), signed_pure_obstruction/PROOF.md (pure-no-3 cap), source_bundle/PROOF.md (index exclusions), small_leaf_packet_budget/PROOF.md (subpower divisor bounds), affine_block/PROOF.md (finite prime-return bound).
- Graham's ascending path comparison: https://www.fq.math.ca/Scanned/27-5/graham.pdf
No formal proof or comprehensive priority claim. The new estimates and limit theorem do not resolve general boundedness.
