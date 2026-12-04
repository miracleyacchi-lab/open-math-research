# Erdős 1052 — all-packet ancestral cuts, global divisor-product caps, and binary packing

2026-12-04 JST. M: mathematical proofs; C: executed exact arithmetic controls; O: original H2 remains OPEN. No official submission, role, or target change. Starting ledger blob 8e61c0641f23929aab8a86eecf896e1d1747ed31.

## 1. Domain, definitions, and prior work

Assume a,e>=1 and a finite set P of distinct primes other than 2,5 satisfying the exact balance E:
    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.
The actual ordinary-prime source forests D2,D5 are disjoint and complete by valuation one at each ordinary prime. Write h_p=v2(p+1), w_p=v5(p+1), F(S)=prod_S(1+1/p). Put X=v5(2^a+1)+sum_D2 w_p, H=1+sum_D5 h_p, K=#{p in D5:w_p>0}. The exact inherited identities are
    F(P)<2, H=1+floor(X log2 5)<=a+1, 1<=X<=e, K<=H-1 and K<=e-X.
Here H includes the factor 2 of the five-source, which has valuation one. Write e=b*u with b=2^v2(e), u odd, t=tau(u), r=omega(u).
The original H2 additionally assumes e>=41, 8 not dividing e and the recorded congruence filters; the five-source results below do not need those additional restrictions. The binary result in Section 5 is for odd e.

Reviewed the latest ledger and original [local quotient proof](../local-quotient-charge-20261204/PROOF.md), [all-divisor power-charge proof](../all-divisor-power-charge-20261204/PROOF.md), [joint budgets](../joint-budgets-20261204/README.md), its WIDTH.md and CROSS_TRANSFER.md, [paired-packet-growth](../../Research/2026-12-01/paired-packet-growth/README.md), [packet-leaf](../../Research/2026-12-01/packet-leaf/README.md), [forced-parent](../../Research/2026-12-02/forced-parent/README.md), and [local-packet-charge-cap](../../Research/2026-12-02/local-packet-charge-cap/README.md). The prior local quotient proof uses two successive real cuts for (5^n+1)/(5^m+1). Here we extend the first real cut to arbitrary grouped cyclotomic factors and preserve the multiplicities of equal charges. This differs from the prior full-source polynomial support bound depending on charged width. The earlier binary squarefree-pair growth, prime-power growth, forced Mersenne leaves, and positive-packet facts are prior inputs, not claimed anew. No exhaustive line-by-line review of the entire archive or literature priority is claimed.

Public original problem: https://www.erdosproblems.com/1052 (open). Classical fixed-component finiteness: Subbarao--Warren, CMB 9 (1966), 147--153, DOI 10.4153/CMB-1966-018-4. Graham's squarefree odd-part paper: Fibonacci Quarterly 27 (1989), 317--322, https://www.fq.math.ca/Scanned/27-4/graham.pdf. The only external analytic theorem used in the new optional binary power bound is the positive-rational form of Matveev as explicitly stated in Languasco, Luca, Moree and Togbe, Theorem 2.1 (2025), https://doi.org/10.1007/s12188-025-00293-9, checked in publisher HTML.

## 2. Local bound on the effective index of ANY five-source cyclotomic group

Suppose Q=Phi_(2d)(5^B) is a product of a subset of the genuine factors Phi_(2v)(5^b), v|u, where d is odd and B>=1. In particular this includes each individual packet and the multi-pair groups in Section 3. Take the actual ordinary descendant forest S of Q; by unique supply it is disjoint from the forests of the unused factors. Define
    D=B*phi(d), m=B*d/rad(d), c=v2(Q)+sum_S h_p, k=#{p in S:w_p>0}, W=sum_S w_p.
Let n_1,...,n_s be the multiplicities of the DISTINCT positive values of w_p in S (s=0 allowed), and J=prod_(i=1)^s(1+n_i). Cancellation gives Q F(S)=2^c 5^W. For the empty product use J=1. The result is
    **m < (c+1) J <= (c+1) 2^k.** (1)

Proof. Put x=5^-m. Mobius inversion gives
    f=Q/5^D=prod_(v|rad(d))(1+x^v)^mu(rad(d)/v).
All v are odd, so the sum of their x^v is <=x/(1-x^2)<=5/24. Applying prod(1-y_i)>=1-sum y_i to the signed product and its inverse gives 3/4<=f<=4/3 and |f-1|<2*5^-m. In particular Q>2, is coprime to 5, and v2(Q)<=1. Thus c>=1.

For integer T>=1 mark every vertex with w_p>=T and all its ancestors; denote their union U. Write W_hi=sum_{p:w_p>=T} w_p, W_lo=W-W_hi. The unmarked downward-closed complement has boundary roots Bnd (unmarked actual roots and unmarked children of marked vertices). Exact ordinary cancellation gives
    Q F(U)=A 5^W_hi,
    A=2^(v2(Q)+sum_U h_p) 5^(sum_{p in U,w_p<T}w_p) prod_{p in Bnd}p <=2^c5^W_lo.
The inequality uses cancellation on the complement and F(S\U)>=1. Each marked label is at least a descendant with positive charge >=T, so p+1>=2*5^T on U. Because F(U)<2 and |U|<=c,
    0<=F(U)-1< c*5^-T.
Put V=f F(U)=A5^(W_hi-D). If U is nonempty, A is even and V cannot equal 1. If U is empty, V=f!=1 by Q coprime to 5 and D>=1. Since V>=3/4, its reduced denominator is <=2A, and
    |V-1|>=1/(2A)>=1/(2^(c+1)5^W_lo).
Conversely |V-1|<2*5^-m+2c*5^-T. For every c>=1, 5^(c+1)>4(c+1)2^c (base c=1 and increasing ratio). Therefore
    min(m,T)<c+1+W_lo. (2)

List the distinct positive charges w_1<...<w_s, with multiplicities n_i. Write B0=c+1, W_i=sum_{j<=i}n_j w_j. Taking T beyond m and all charges gives m<B0+W_s. Let i0 be the least i>=0 with m<B0+W_i. For each i<=i0 (i>=1), apply (2) at T=w_i, so W_lo=W_(i-1), m>=B0+W_(i-1), and w_i<B0+W_(i-1). Consequently B0+W_i <=(1+n_i)(B0+W_(i-1)). Iteration proves (1), since 1+n<=2^n for integer n>=0. The case s=0 follows directly. This also proves the entire five-source cap
    **e < (H+1)prod_l(1+N_l) <= (H+1)2^K**, (3)
where N_l count the global distinct positive charge levels: take Q=5^e+1=Phi_2(5^e), B=e,d=1. In particular if there are at most s>=1 distinct positive charge values, e<(H+1)(1+K/s)^s (pad zero multiplicities), a polynomial relative cap for fixed s. If there are none, e=X by the exact five-adic budget. Since H=1+floor(X log2 5) and K<=H-1, (3) implies e<(3X+2)5^X, refining the previous e<8X5^X constant in the exact-balance setting. This refinement does not assume bounded s or K in general.

## 3. Multi-prime divisor partition and an exact product bound

Write u=prod_q q^j_q. For any subset A of its prime factors partition the divisor lattice as follows. In each selected q-coordinate pair exponents 0 and 1, leaving 2,...,j_q as singletons. Unselected coordinates remain individual. Take the Cartesian product of these groups. Each group is a set of genuine cyclotomic packets with disjoint ordinary support. Its product is Phi_(2d)(5^B), where B=b times the product of paired primes in that group, and d contains the remaining fixed exponent powers. Indeed, for q odd prime and q not dividing d,
    Phi_(2d)(x) Phi_(2dq)(x)=Phi_(2d)(x^q),
by Mobius inversion; iterating proves the product formula. Thus (1) applies to every group, including groups of many factors.

The number of groups is g=prod_(q in A)j_q * prod_(q notin A)(j_q+1). Define
    beta_j=j(j-1)/(2(j+1)),
    alpha_j=(j-1)/2+1/j,
    delta_j=alpha_j-beta_j=1/2+1/[j(j+1)].
For each selected prime q the effective exponent contributions over its j choices are 1,1,2,...,j-1 (if j=1 just 1), with average alpha_j. For an unselected prime the j+1 choices contribute 0,0,1,...,j-1, average beta_j. Therefore the PRODUCT of effective indices over all groups is exactly
    prod_G m_G=b^g prod_q q^(g gamma_j),
where gamma_j=alpha_j for q in A and beta_j otherwise. The exponents g gamma_j are integers. Disjointness gives sum c_G=H and sum k_G=K. Taking products in (1) and applying AM-GM yields the exact integer inequality
    **g^g b^g prod_q q^(g gamma_j) < (H+g)^g 2^K.** (4)
It also yields the stronger grouped-level inequality
    **g^[g(s+1)] b^g prod_q q^(g gamma_j) < (H+g)^g prod_l (N_l+g)^g**, (5)
since prod_G(1+n_(G,l))<=(1+N_l/g)^g for each global charge level, allowing zeros. Here s is the number of global distinct positive charge values; s=0 gives an empty product. The minimum of the two upper bounds may be used. Neither statement requires squarefree u or bounded multiplicities. Every subset A is allowed; one may optimize over A without assuming an exponent bound.

## 4. Explicit global upper bounds for e and repeated exponent powers

For A empty, g=t and gamma=beta. Since beta_j>=(j-1)/4,
    **u/rad(u) < b^(-4)(1+H/t)^4 2^(4K/t)**. (6)
The precise beta_j version (4) is stronger and integral.

Assume u>1. Take A={q}, g=j_q*t/(j_q+1)>=t/2. By (4),
    log2 b + sum_p beta_(j_p) log2 p + delta_(j_q) log2 q
        < K/g+log2(1+H/g) <= 2K/t+log2(1+2H/t).
Choose the maximum over q. For R=max(4,r), every j>=1 satisfies
    beta_j+delta_j/r>=j/R.
For j=1 this is 1/r>=1/R; j=2 is (r+2)/(3r)>=2/R; j>=3 follows from beta_j>=j/4. The maximum is at least the mean over the r primes, so log2 e/R is at most the left side for the maximizing q. Therefore
    **e < (1+2H/t)^R * 2^(2RK/t)**. (7)
Inserting H<=a+1,K<=H gives a relative cap in a. With (5), the sharper alternative is
    **e < [(1+2H/t) min(2^(2K/t), prod_l(1+2N_l/t))]^R**. (8)
If u is squarefree, beta_j=0, delta_j=1; choose its largest prime Q and use e<= (bQ)^r, giving (7),(8) with R=r even if r<4. If at most s>=1 distinct charges occur, AM-GM further replaces the product by (1+2K/(st))^s. The u=1 case is covered by (3), not by the r>0 derivation.

As H>=t (each individual factor has at least one dyadic charge) and K<=H, log2(1+2H/t)<=2H/t. Consequently (7) implies H>t*log2 e/(4R). Equivalently (7) forces K>(t/(2R))*log2 e -(t/2)*log2(1+2H/t). These lower bounds are consequences, not absolute upper bounds on H. The all-divisor partition improves on just one divisor chain when there are many factors. For example for squarefree u with r=6 and t=64, (7) is e<(1+H/32)^6*2^(3K/16). This is a symbolic conditional example, not an actual solution.

## 5. Binary-source all-divisor packing, odd e, including zero-charge packets

For odd e, 3 is a root of the five source. Hence no ordinary binary vertex is 3 or 2 mod3. The binary exponent a is even, since odd a would supply 3 again. If 4 divides a, 5 does not divide 2^a+1 and every ordinary root is 1 mod3, impossible since the source is 2 mod3. Thus a=2s with s odd. Also 9 does not divide s: otherwise 109 divides 2^18+1 and hence 2^a+1, supplying 11 and then 3, a collision. These are inherited parity facts, rederived here. Let t2=tau(s). Write Q_d=Phi_(2d)(4) for d|s, W_d=v5(Q_d)+sum_{S_d}w_p and H_d=sum_{S_d}h_p. Then Q_d F(S_d)=2^H_d 5^W_d, sum W_d=X, and F(D2)<3/2. The definition permits an empty forest with positive source charge (Q_1=5).

We need the prior pure-packet lemma. For m=2*d/rad(d) even, x=2^-m<=1/4, eps=mu(rad(d)), f=Q_d/2^(2phi(d)), separate the term at v=1 in the normalized Mobius product. Remaining odd terms sum <=S=x^3/(1-x^2). Thus
    (1+x)^eps(1-S)<=f<=(1+x)^eps/(1-S).
For eps=+1 this implies 1<f<1/(1-x)<=4/3, so W_d=0 would give F>=2/f>3/2, impossible. For eps=-1, 1-x<f<1, and pure W_d=0 forces F=1/f with 1+x/2<F<1/(1-x). Each leaf is a Mersenne prime 2^h-1 with h an odd prime (3 absent). Its own factor forces h>m. If the leaf 2^(m+1)-1 is absent then all h>=m+3, and disjoint upward paths from the leaves have abundance <=prod_h(1-2^(1-h))^-1 <=1/(1-x/3)<1+x/2. The path bound follows by selecting one child at each internal vertex and telescoping with parent >=2*child-1. This contradicts the pure packet abundance. Thus negative pure packets force m+1 prime. In particular every packet with m>2 and m=2 mod3 is charged, irrespective of its sign. A pair (d,dq), q not dividing d, is charged because one has positive sign. This carefully handles the zero-charge issue, which prevents naive exchange of 2 and 5 in Section 2.

New packing result. For t2>=65536, put L=floor(log2 t2)>=16. There exist at least t2/4 disjoint groups (singletons or pairs) of binary packets, all with positive charge and effective m>=L. For each exponent choice i=0,...,j at prime p|s, its contribution to d/rad(d) is p^max(0,i-1). At p=3 only i=0,1 occur, so contribution is 1. At each other prime, the number of choices giving 1 mod3 is at least the number giving -1. Multiplying parity counts (difference is the product of local differences), at least half of all divisor choices give d/rad(d)=1 mod3.

If the largest q|s is >=L, write s=q^j v. Pair (d,dq) for every d|v; all are charged and their effective m>=q. Additionally keep singleton d*q^i for i=3,5,...,j with d/rad(d)=1 mod3, hence m=2 mod3 and m>=L; at least tau(v)/2 per such layer. The total is >=tau(v)[1+floor((j-1)/2)/2]>=t2/4. If q<L, there are r2<=L/2 odd prime labels. For fixed m repeated exponents are determined, with at most 2^r2 optional squarefree choices. At most (L-1)2^r2<=2^L/4<=t2/4 packets have m<L (16L^2<=2^L for L>=16). Of the at least t2/2 packets with m=2 mod3, retain those with m>=L, leaving at least t2/4 charged singletons.

Every retained group has normalized f with |f-1|<2*2^-m<4/t2. For total charge c>=1 in a group, T=fF=5^c*2^z, z integer. If c<=w, |T-1|>=g0=1/(2*5^w): unique factorization, and if T>1 its denominator is <=5^w, whereas if T<1 use denominator >=5^c+1. If t2>=16/g0, F>=1 forces T>1, and F-1>g0/2. Disjointness and prod F<2 give sum(F-1)<1, so fewer than 2/g0<=t2/8 groups have c<=w. Therefore X>= (t2/8)(w+1). Choose w=floor(log_5(t2/32)) to obtain
    **X >= (t2/8) log_5(t2/32)**, t2>=65536. (9)
The old squarefree and prime-power superlinear bounds are not counted again. The new scope includes all multiplicity patterns in the odd-e branch. In particular t2 log t2=O(X)=O(e).

Optional fully explicit analytic improvement: for high-base groups T in (1/2,4), z!=0 and |z|<=3c+1. For c<=w apply the positive-rational two-log Matveev theorem with bases 5 and 2, B=4w, and heights ln5 and ln2. Its coefficient 1.4*30^5*2^4.5*ln2*ln5<2^32=:K0. Thus |T-1|>exp[-K0(1+ln(4w))]>(16w)^(-K0). Take w=floor(t2^(1/K0)/32), t2>=32^K0, so 16/g0<=t2. The same count gives X>= t2^(1+1/K0)/256 for t2>=32^K0. The very large threshold is explicit; stronger asymptotic two-log estimates can be substituted, but are not needed for the new elementary theorem. The Matveev input is an external paper theorem, not proved by the numerical tests.

## 6. Verification, remaining gaps

Local Python 3.13.5 + SymPy 1.14.0. Run python audit.py > verification.json; repeated twice and cmp succeeded. The actual output records:
- 180 normalized five factors, 180 composite-label synthetic forest controls (174 positive-charge), 6 admissible prime forests and 29 rejected small prime-forest constructions, 707 real-cut identities.
- 111 multi-pair identities by recursive exact integer division, 512 all-subset groupings, 20000 coefficient inequalities and 2500 grouped-charge product checks.
- 260 binary normalization envelopes, 250 independent enumeration/parity comparisons, 3819 large-prime packings and 578 small-prime packings, 15650 rational gaps and 485 packing threshold checks.
Synthetic/composite-label configurations and locally admissible packet forests are NOT actual H2 solutions. These finite tests check formulas, counts and inequalities; they do not prove the universal results or the external transcendence theorem. Code SHA256 002b278f2cfae710679727d7e031a49bcc29693fc20d22d6e098c897fccb4c6c, Git blob 3c42a044f443a3f1025c470a9230d4830a47d2f6; JSON SHA256 76653be9d7446df5fdd8fd5a91f7a0b53e121c2cdb3c404a24dada9b9d545f70, blob 92ea5aa1f7085af0738c32037026db2d4977d98c. Lean/lake not installed in the local container; no new kernel verification or axiom audit.

All proved inequalities are relative. In particular t2 bounded with a=2s and unbounded prime s is not excluded. Likewise the regime with bounded t and jointly unbounded H,K,a,e can obey (7); (7) does not supply a uniform upper bound on H. The binary all-divisor proof relies on odd e and v3(s)<=1, and cannot be applied as written to the other parity branches. Original H2 and Erdős 1052 remain open. Next use actual cross-source disjointness or a bound on complexity of both forests, rather than assuming either transfer or exponent-prime size bounded.
