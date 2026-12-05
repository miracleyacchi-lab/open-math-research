# Refined all-parity logarithmic divisor bounds (2026-12-05 JST)

M: paper proof (uses the already cited real linear-form theorem of Matveev); C: executed finite exact regressions; O: original H2 and Erdős #1052 remain open. No official submission, target or role change.

Prior inputs: [logarithmic divisor packing](../logarithmic-divisor-packing-20261205/PROOF.md), exact blob bfbd2bc5b8075a094da64aea486106327502bf3b; [all-packet ancestral cuts](../all-packet-cut-20261204/PROOF.md), blob 8e71dfa9761034007194d8840ad2e8779306d883; earlier signed transport, prime-power packet and unsigned packet-cover arguments recorded in LEDGER. Reviewed the current ledger and selected relevant original manuscripts, not the entire historical archive line by line. The inherited upper exponent 4 in the binary divisor bound is reduced to 3 uniformly and to 2 for low dyadic valuations. Additional dependence on both v3(a), v5(a) is derived. Individual five-source prime-power caps are corollaries of the prior ancestral-cut result, not a proof of finiteness.

## 1. Domain and notation

Assume positive integers a,e and a finite set P of distinct primes outside {2,5} satisfying the exact necessary balance

  (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.  (E)

The original H2 imposes additional congruence and e restrictions, none of which is needed for the results below. Ordinary valuation one gives disjoint complete downward forests D2,D5 generated from the two sources. An ordinary prime q in p+1 is a child of p, necessarily q<p. Define h_p=v2(p+1), w_p=v5(p+1), F(S)=prod_{p in S}(1+1/p), X=v5(2^a+1)+sum_{p in D2}w_p and Y=sum_{p in D5}h_p. Then

  F(P)<2, (1+2^-a)F(D2)=5^X/2^Y,
  (1+5^-e)F(D5)=2^(Y+1)/5^X,
  1<=X<=e, Y=floor(X log2(5))<=a.

Write a=b*u, b=2^k, k=v2(a), u odd, u=prod_q q^j_q. All q in exponent factorizations are odd primes. Use tau for the positive divisor count and omega for distinct prime count.

For either source base beta=2 or 5 and its other prime gamma=5 or 2, n=b*u, its cyclotomic factors Phi_{2d}(beta^b), d|u, have disjoint ordinary root sets and complete forests. For any group whose product is Q=Phi_{2R}(beta^m) with squarefree odd R, put D=m phi(R), f=Q/beta^D, and let W be the total cross-base valuation (in Q and all successors of its ordinary forest S). Cancellation yields QF(S)=beta^H gamma^W with a nonnegative integer H. Thus T=fF(S)=gamma^W/beta^z, z=D-H. For binary groups, W is part of the total X; for five groups W is part of Y+1.

## 2. Uniform high-base witness budget (inherited, with details)

Let B=4X+4, ell=bitlength(B), K0=2^32, M=K0(ell+2)+4, g=2^(4-M), J=2M(M+1), L0=ceil(log_3 M). In particular M=O(log(X+2)) and M>=128.

For x=beta^-m, the Mobius product is f=prod_{v|R}(1+x^v)^mu(R/v). The factors with v>=3 and their inverses have product between 1-S0 and 1/(1-S0), where S0=x^3/(1-x^2). For m>=7, the estimates give |f-1|<2x and sign(f-1)=mu(R). For mu(R)=-1 the stronger bounds 1-x<f<1-x+2x^2 hold: use S0<x^2 for the lower bound and 1/(1-S0)<1+2S0, 2S0< x^2, 1/(1+x)<=1-x+x^2 for the upper bound.

Consider W>0 and m>=M. Then T in (1/2,3), z>=0 (a negative z makes T>=10), and z<=3W in base 2, z<=W in base 5. Thus the exponents in T are bounded by B. Since gamma and beta are distinct primes, T!=1. Matveev's real/rational lower bound gives |T-1|>(4B)^(-K0)>=g. Reference: J.-H. Evertse, Diophantine equations, chapter 5, Theorem 5.4, https://pub.math.leidenuniv.nl/~evertsejh/dio17-5.pdf (printed p.78, theorem and page image checked); the two-base constant is less than 2^32. As T>=f>1-g/8, necessarily T>1+g, so F(S)-1>g/2.

For a finite ordinary forest partition into ascending paths by selecting one child at each internal vertex. Each path starts at a distinct original leaf p. The next vertex q>=2p-1 gives (p+1)/p*(q+1)/(q-1)<=(p+1)/(p-1), hence the full path product is <=(p+1)/(p-1). Every leaf is ell=2^h 5^w-1 with h>=1,w>=0, and distinct leaves have distinct pairs (h,w). If all leaf ell+1>2^(2M), sum the geometric series in w for h<=2M and both series for h>2M to get
  s=sum_leaves 2/(ell+1) <= (5/2)(2M+1)2^(-2M)<g/4.
Then F(S)<=1/(1-s) and F(S)-1<g/2, a contradiction. Thus each high-base charged group contains a leaf with h<=2M,w<=M. A disjoint collection has at most J such groups.

For a binary high group with mu(R)=+1 and W=0, T=fF(S)>1 is a power of 2 and T<3, hence T=2. Its F(S)=2/f>2/(1+2*2^-M)>sqrt(2). Since the product of disjoint group abundances is <2, at most ONE such positive-leading pure group can occur in a disjoint collection. Consequently the number of positive-leading high groups is <=J+1. Always retain this possible exception unless stronger branch assumptions remove it.

## 3. Adjustable prefix cuts and the parity improvement

For any d0|u write d0=prod_q q^k_q, 0<=k_q<=j_q. On each exponent axis partition 0,...,j into the prefix 0,...,k and the singletons i>k. The product group is Q=Phi_{2R}(beta^(bA)), R the product of primes whose cells are singletons and A the product of q^k for prefix cells and q^(i-1) for singleton cells. The identity follows from
  prod_{i=0}^k Phi_{2d q^i}(x)=Phi_{2d}(x^(q^k)),
  Phi_{2d q^i}(x)=Phi_{2dq}(x^(q^(i-1))) for i>=1,
for q odd and q not dividing d, iterated over the axes. Groups are disjoint, A is a multiple of d0, and AR|u. Each group contains at most tau(d0) original factors. Put L_q=j_q-k_q and G=prod_q(L_q+1). Then tau(u)<=tau(d0)G. If u>=M one can choose d0>=M with tau(d0)<=C_delta M^delta for every fixed delta>0: take a prime divisor >=M if available, otherwise multiply prime factors with repetitions until first crossing M, so d0<M^2, and apply the elementary divisor bound tau(n)<=C_eta n^eta. This bound follows by absorbing each exponent factor j+1 into p^(eta j) for all sufficiently large p, and taking a finite product of the suprema for the remaining p. If u<M, tau(u)<=u<M already.

Let r be the number of active axes L_q>0. The positive-leading group count N+ is EXACTLY
  2N+ = G + prod_q(1-L_q).
This follows by counting the parity of the number of singleton choices: each axis contributes one positive and L_q negative choices. For even r, N+>=G/2, so G<=2(J+1). For odd r>=3, pair the prefix and first singleton on any active axis while fixing all other axes. There are G/(L_q+1) such disjoint pairs with one positive-leading group each. Choose a smallest L_q+1<=G^(1/r), obtaining
  G^(1-1/r)<=N+<=J+1,
  G<=(J+1)^(r/(r-1))<=(J+1)^(3/2).
For r=0, G=1. The r=1 case uses the prime-power bound of section 5. These arguments do not require charge-zero exclusion for arbitrary negative-leading groups. Thus uniformly G=O(M^3) and
  tau(a_odd)=O_epsilon((log(X+2))^(3+epsilon)).   (A)
When r is even the exact group bound is already O(M^2), and when r>=3 is odd the exponent improves with r. All counts are of actual disjoint forests, not distinct integer choices without supply ownership.

## 4. Pure negative groups and the two low dyadic branches

Suppose m>=7, mu(R)=-1, W=0, beta=2. Then T=fF(S) is a power of 2 in (1/2,2), hence T=1. Put x=2^-m. We have
  1/(1-x+2x^2)<F(S)<1/(1-x).
All leaves are Mersenne primes 2^h-1 with h>m (otherwise their own factor alone contradicts the upper bound). Such h must be prime, and therefore odd for h>7. If m is odd, the sum of all leaf weights 2^(1-h) is <=2x/3, contradicting the lower bound since 1-x+2x^2<1-2x/3. This covers b=1.

For b=2, m=2s with s odd and s>=7 for m>=M. Define A_n^eps=2^n+eps*2^((n+1)/2)+1 for n odd, eps=+/-1, and chi(q)=+1 for q=1,7 mod 8 and -1 for q=3,5 mod 8. Then A_n^+ A_n^-=2^(2n)+1, gcd(A_n^+,A_n^-)=1 and
  A_n^eps divides A_(nq)^(eps chi(q))
for odd q. For divisibility write U=2^n,V=2^((n+1)/2); modulo A_n^eps, U^2=-1, eps V=-(U+1), then substitute q mod 8 into U^q+eps chi(q)V U^((q-1)/2)+1. The character chi is multiplicative. Define
  Q_eps=prod_{v|R} (A_(sv)^(eps chi(v)))^mu(R/v)
where the superscript in parentheses is the SIGN, and the outer exponent is the Mobius exponent. Each factor in this product divides the same reference signed half A_(sR)^(eps chi(R)). The two reference halves are coprime. Hence for each prime its valuation in at most one Q_eps can be nonzero, and this valuation equals its valuation in Q_+Q_-=Q, a positive integer. Thus each Q_eps is an integer, including at 5; this avoids assuming individual quotients remain integral merely from formal factorization. Their ordinary forests are disjoint by (E). When W=0 both have only dyadic smooth charge.

Normalize f_eps=Q_eps/2^(s phi(R)). With x=2^(-(s-1)/2)<=1/8, the leading v=1 factor is (1+eps*x+x^2/2)^(-1); for v>=3, x_v=2^(-(sv-1)/2)<=x^v, and each signed factor and inverse lie between 1-2x_v and 1/(1-2x_v). The tail product is bounded between 1-S and 1/(1-S), S<=2x^3/(1-x^2)<x^2. Therefore
  f_->(1-x^2)/(1-x+x^2/2)>1,
  f_+>(1-x^2)/(1+x+x^2/2)>1/2.
Then T_-=f_-F(S_-)>=2 and T_+=f_+F(S_+)>=1, both integral powers of 2. Their product >=2 contradicts fF(S)<2. This signed argument works for arbitrary squarefree R, not only a prime-power quotient. Under W=0 no direct or successor 5 charge appears in either signed forest.

Consequently for k=v2(a)=0 or 1 every high negative-leading group is charged. All positive-leading groups are charged except possibly the unique exceptional group from section 2. Hence G<=J+1 and
  tau(a_odd)=O_epsilon((log(X+2))^(2+epsilon)) if v2(a)=0 or 1.  (B)

## 5. First-parent obstruction and the individual odd-prime multiplicity

For m even in the pure negative case of section 4, the leaf 2^(m+1)-1 must occur, else all leaf h>=m+3 and the sum of leaf weights <=x/3. Denote this leaf by ell. Every forest label is >2^m-1, by F(S)<1/(1-x); hence no 3 occurs. No label can be 2 mod 3, since its successor would supply 3. All pure dyadic heights are odd from the row identity mod 3. If ell has no parent or its first effective multiplier is not 2, the latter multiplier is >=8 (h>=3 or h=1 with an ordinary sibling >=7). Select a path through ell and its parent if present. Its path product is <=1/(1-5x/8); all other paths contribute <=1/(1-x/3). But
  (1-5x/8)(1-x/3)-(1-x+2x^2)=x(1-43x)/24>0
for m>=7, contradicting the lower bound on F(S). Thus the actual unary parent 2^(m+2)-3 is prime. In particular a high pure negative group is impossible for m=2 mod 3, m=4 mod 5, or m=6 mod 10: the first two force composite Mersenne exponent m+1, the last forces the parent divisible by 11. Positive-leading groups are charged or belong to the single exceptional pure case. This first-parent lemma is an inherited obstruction, rederived to specify all hypotheses.

For a prime-power axis q with multiplicity j, the genuine layers
  Q_i=(2^(m_i q)+1)/(2^m_i+1), m_i=b q^(i-1), i=1,...,j,
are disjoint negative-leading packets, and high layers have no two consecutive pure layers. For b=1 and b=2 this follows from section 4 at m_i>=M. For b>=4 and q=3, if a high layer were pure then F=1/f, H=2m_i and each leaf costs h>=m_i+1, so exactly one leaf and one unary path with root Q=2^(2m_i)-2^m_i+1. The affine expansion of that path from ell=2^(m_i+1)-1, with total internal height m_i-1, has intercept 2^(m_i-1)-1, whose binary uniqueness forces all internal multipliers 2. All m_i labels 1+2^(j'+1)(2^m_i-1), 0<=j'<m_i, must be prime. If 5|m_i, the root has proper divisor z^2-z+1 with z=2^(m_i/5). Otherwise m_i even>=10, ord_11(2)=10 and 2^m_i-1 nonzero mod 11, so one of the first ten labels is divisible by 11. For q!=3, k odd, even i-1 gives m_i=2 mod 3. For k even, q!=5, even i-1 gives m_i=1 or 4 mod 5; since m_i is even these trigger one of the two parent/leaf obstructions. For k even and q=5, odd i-1 gives m_i=2 mod 3. This proves the required no-consecutive-pure property for all high layers. At most L0 initial layers have m_i<M and at most J high layers are charged. Therefore
  v_q(a)=j<=2J+L0+1 for every odd prime q.  (C)
For r=1 in section 3, G<=j+1<=2J+L0+2, completing (A). The individual multiplicity cap is an inherited ingredient, not claimed as a new absolute bound.

## 6. Both small-prime multiplicities constrain high dyadic branches

For k>=2 write j_3=v3(a), j_5=v5(a) (absent prime means 0). Let L*=4+ceil(log_3 M), Z=J+1. Choose delta>0, to be absorbed into epsilon at the end. We first prove a bound
  tau(u) <<_delta M^delta Z L* (1+j_r)
for r=3 when k odd, r=5 when k even.

If b>=M take d0=1. If b<M and there exists q!=r with some even k_q<=j_q and b q^k_q>=M, choose d0=q^k_q with the minimal even k_q. In both cases d0 is a square prime to r, m>=M in every group, and tau(d0)<=L*. If no such square cut is possible, all q!=r have j_q+1<=L* (use the largest even exponent <=j_q, or j_q=1). For u>=M take the generic divisor cut of section 3. If a q!=r remains active, the prefix/first-singleton pairing gives G<=Z L*. If no such axis remains active, use (C) or G=1. This gives a stronger bound independent of j_r in the no-square-cut case. The trivial u<M case is included.

For the square cut, the exponent-offset list on an active axis L_q>0, relative to d0, is 0,0,1,...,L_q-1; on an inactive axis it is just 0. Restrict the r-axis (whose cut exponent is 0) to the cells with zero offset so r does not divide A. This retains at least 1/(1+j_r) of all groups. Use the quadratic character modulo r on A. Each other axis with a nonresidue q has at least half of its offsets even; a residue q is always positive. By independence and multiplicativity the product character is positive on at least half of the retained groups (the product of the individual nonnegative signed biases is nonnegative). Since d0 is a square, for k odd and r=3 this forces m=bA=2 mod 3; for k even and r=5 it forces m quadratic-residue mod 5, hence 4 mod 5 or 6 mod 10. By section 5, every such group is charged or is the at-most-one positive-leading pure exception. Thus G/[2(1+j_r)]<=Z. Multiplying by tau(d0)<=L* proves the bound.

Next obtain the corresponding bound using the OTHER prime. For k odd, if j_3<=L*+2, the first bound already gives O_delta(M^delta Z (L*)^2), independent of j_5. If j_3>L*+2, take the smallest nonnegative even cut k_3 with b*3^k_3>=M (take 0 if b>=M), and d0=3^k_3. It is prime to 5 and leaves L_3=j_3-k_3>=2. The quadratic character mod 5 of 3 is negative. For L>=2 the offset list has both even and odd proportions >=1/4, so convolution with the other independent axes leaves BOTH product-character signs with proportions >=1/4. Restrict the 5-axis to zero offset (at least 1/(1+j_5) of groups). On the negative-character groups for A, b=2^k also has negative character mod 5, so m has positive character, giving the same forbidden 4 mod 5 or 6 mod 10. Hence G/[4(1+j_5)]<=Z and tau(u)<=4Z L*(1+j_5). For k even use the symmetric argument: if j_5 small the first bound suffices; otherwise a square cut in 5 leaves at least two active offsets, 5 is a nonresidue mod 3, and retaining the 3-axis at offset 0, the negative-character groups have m=2 mod 3 because b=1 mod 3. The same count holds with j_3.

Together these two estimates give
  tau(u) <<_delta M^delta Z (L*)^2 (1+min(j_3,j_5)).
Combine with (A) (before epsilon absorption) and choose delta smaller than epsilon; absorb logarithmic factors L* into the remaining epsilon. Uniformly for k>=2,
  tau(a_odd) <<_epsilon (log(X+2))^(2+epsilon)
      * (1+min(log(X+2),v3(a),v5(a))).  (D)
In particular the 2+epsilon exponent holds when at least one of v3(a),v5(a) is bounded, including 15 not dividing a. More quantitatively, if along an unbounded-X sequence tau(a_odd)/log(X+2)^(2+eta) tends to infinity for some eta>0, both v3(a) and v5(a) must grow at least as a positive power of log(X+2) (apply (D) with epsilon=eta/2). Such a sequence must also have v2(a)>=2 eventually in this subsequence by (B). This is a necessary complexity condition, not proof either multiplicity is bounded.

## 7. Five-source individual prime-power bounds and distribution of charge

Re-use the previous [all-packet ancestral-cut](../all-packet-cut-20261204/PROOF.md) M1, rechecked: for a genuine five-source group Q=Phi_{2R}(5^m), c=v2(Q)+sum_S h, k_S=number of w_p>0 in S, and n_i multiplicities of distinct positive w values, one has
  m<(c+1) prod_i(1+n_i)<=(c+1)2^k_S.
For clarity its proof marks vertices with w_p>=T and all their ancestors U, cancels ordinary factors, and writes QF(U)=A5^W_hi with A<=2^c5^W_lo. F(U)-1<=sum_{p in U} F(U)/(p+1)<c5^-T when U is nonempty (all such labels p+1>=2*5^T); the empty case is zero. The normalized value fF(U)!=1 by parity of A if U nonempty, or coprimality of Q to 5 otherwise. Its reduced denominator is <=2A since fF(U)>=3/4, giving min(m,T)<c+1+W_lo by comparison with 2*5^-m+2c*5^-T. Increase T through distinct positive charges until first crossing m; the partial sum plus c+1 increases by at most factor 1+n_i at each step, proving the displayed bound. This entire local bound is prior work.

Set e=b_e*v, t=tau(v), H5=Y+1, K5=number of positive w sites in D5, K5<=H5-1. Fix q^j||v. Pair 0 and 1 on the q-axis, retain all higher exponents as singletons and leave other axes unpaired. There are G=j*t/(j+1) disjoint groups. Their q-exponent contribution to the geometric mean of m is alpha_j=(j-1)/2+1/j. Thus, by multiplying the inherited local bounds and AM-GM (and dropping other axes' positive contributions),
  b_e q^alpha_j < (1+H5/G) 2^(K5/G).
Since alpha_j >= (j+1)/3 (equivalent to (j-2)(j-3)>=0 for integer j>=1), this gives the individual cap
  q^j < b_e^(-j/alpha_j) (1+H5/G)^(j/alpha_j)
                 2^((j+1)K5/(alpha_j*t))
      <= (1+2H5/t)^3 2^(3K5/t).
This is a direct multiplicity-sensitive corollary of the previous group-product inequality; it controls the magnitude of each individual prime power, not just tau(v). One can retain the tighter level-multiplicity product from the prior lemma instead of 2^(K5/G).

A different full-prefix cut 0,...,j on that axis produces G'=t/(j+1) groups with every effective m>=b_e q^j. This gives
  b_e q^j < (1+H5/G') 2^(K5/G').
At least G'/2 of these groups have c_g<=2H5/G' since sum c_g=H5. Each of those groups must have strictly more than
  log2(b_e q^j/(1+2H5/G'))
positive 5-charge sites. This is a distributed necessary charge condition for a large exponent prime power, with no bound on the other exponent primes. The previous whole-e caps and five divisor bound O_epsilon(log(X+2)^(2+epsilon)) remain valid.

## 8. Verification, status and next objective

Executed finite exact BigInt checks in two identical replays of the same implementation, not an independent implementation: [audit.mjs](audit.mjs), [verification.json](verification.json). Counts per replay: 230 divisor partitions, 3078 group equations, 513 signed factorizations, 76 negative signed gaps, 882 signed transports, 1555 parity profiles including 625 odd-parity power checks, 22621 character profiles including 17940 two-sided checks, 1827 high-layer residue windows, 10000 coefficient comparisons, 994 geometric checks. Code and output were read back from the shared repository. These are finite algebraic regressions, not verification of Matveev or universal mathematical proofs and not a set of actual H2 solutions.

No local lean/lake/elan available; no new Lean-kernel acceptance, no active import changes. Exact H2 target unchanged. Public original problem remains open: https://www.erdosproblems.com/1052 . The new logarithmic bounds sharpen the necessary shape of the odd part of a; they do not bound its prime values, its dyadic part, e, or X absolutely. In particular a=2q with q prime and unbounded is not excluded by a divisor-count estimate. The five-source prime-power caps remain relative to transfer and charge budgets. Neither (A)-(D) nor the prior bounds settle the unbounded-X regime or the bounded-X binary escaping-prime regime. No progress-percentage increase claimed. No official checker, submission, assignment/lease/beat/note or old-repository write.

Next: use distributed charge constraints together with exact order and cross-source ownership to bound a large binary exponent prime or to establish a uniform transfer cap; do not assume either missing bound.
