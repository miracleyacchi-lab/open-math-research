# Erdős 1052 — single primitive packet radical-gap bound and binary escape analysis

2026-12-04 JST. Target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Original H2 remains open. New paper results relative to the mounted records: a bound on the *entire index of a single five-source primitive packet* in terms of its own charge and radical cardinality, plus an explicit gap bound on each successive radical prime valid without a radical-cardinality cap. This does not assume a bound on other packets' charges or on X. For the binary source, bounded positive-charge primitive packets with bounded radical cardinality have non-finite and non-single-ray limits except for an explicitly identified degenerate case. This generalizes the prior odd-quotient result to single primitive factors with multiple escaping primes; the degeneracy is not silently discarded. Neither result closes H2.

## 1. Exact setup

Let a,e>0 and P a finite set of distinct primes different from 2,5 satisfying the exact necessary balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p. (E)

The official H2 also requires e>=41 and specified congruences. Our main theorem needs only (E). An ordinary prime is any prime other than 2,5. Each ordinary prime appearing in P has exactly one supplier, either source or an ordinary p+1, with exponent one, by (E). Ordinary children q|p+1 satisfy q<p. Thus the descendants of distinct source factors whose ordinary prime factors are disjoint form disjoint complete forests. For a source beta^n+1 with (beta,alpha)=(5,2) or (2,5), let n=b*u, b a power of two, u odd, and take d|u. The primitive packet is A_d=Phi_(2bd)(beta). These factors partition the source by cyclotomic factorization. Let S_d be the full ordinary descendant set of its ordinary factors. Write

    c=v_alpha(A_d)+sum_{p in S_d}v_alpha(p+1),
    h=sum_{p in S_d}v_beta(p+1),
    F=prod_{p in S_d}(1+1/p),
    D=b*phi(d), m=b*d/rad(d), f=A_d/beta^D, z=D-h.

Then exact cancellation gives A_d F=alpha^c beta^h, hence F f=alpha^c/beta^z. Also 1<=F<2. Here z is an integer, not presumed positive. Denote the binary and five total charges by X and Y+1, respectively, as in `e1052_multiblock_charge_20261204/PROOF.md`. The exact relations 2X<=Y<3X, X<=e, Y+1<=a+1 follow there from E; we do not need those inequalities for the single-packet theorem. For the whole five source v2(5^e+1)=1, and every ordinary vertex contributes at least one unit of dyadic charge. For an individual five packet c>=1 and |S_d|<=c; proof of c>=1 below.

The full normalized identity (Möbius inversion on the divisor factorization) is

    f=prod_{v|R}(1+x^v)^mu(R/v),  R=rad(d), x=beta^(-m). (1)

The normalized degree satisfies D=m*phi(R). Both identities include d=1. For a product over any finite set of positive exponents, with each factor (1+x^v) raised to +1 or -1, if s bounds the sum of x^v and s<1, then that product and its inverse lie in [1-s,1/(1-s)]. Indeed 1+x^v<=1/(1-x^v) and prod(1-y_i)>=1-sum y_i (induction). Thus its distance from one is <=s/(1-s).

## 2. Rational gap including integer target 2

Let p_1<=...<=p_k be positive primes, k<=c, c>=1, with F=prod(1+1/p_i)<2. Let t=A/B be a reduced positive rational number, B>=1. Assume gcd(B,p_i)=1 for all i, and either B>1 or t>=2. Every prefix F_i (including F_0=1) differs from t. Define Q_i=prod_{j<=i}p_j, so integer cross multiplication gives |F_i-t|>=1/(B Q_i). Then

    |F-t| >= delta=1/[2B(4cB)^(2^c-1)]. (2)

For completeness, suppose |F-t|<delta and put K0=4cB. Inductively Q_i<=K0^(2^i-1). For i<k, F-F_i>=|F_i-t|-|F-t|>1/(2B Q_i); the telescoping sum F-F_i=sum_{j>i}F_(j-1)/p_j <=2c/p_(i+1) yields p_(i+1)<K0 Q_i. Thus Q_(i+1)<=K0 Q_i^2<=K0^(2^(i+1)-1). At i=k the lower bound on |F-t| contradicts |F-t|<delta. This includes k=0. This is the previous gap lemma rederived, not a new claim.

## 3. Five-source normalization and denominator protection

Here beta=5, alpha=2. For x<=1/5 the sum s over all exponents is <=x/(1-x)<=1/4. Thus 3/4<=f<=4/3 and |f-1|<=x/(1-2x). A_d=5^D f>=15/4>2. Also A_d is coprime to 5, and v2(A_d)<=1 since it divides the source. Consequently A_d has at least one ordinary prime divisor and c>=1, |S_d|<=c. In fact v2(A_d)=1 exactly when d=1, since A_1=5^b+1 has valuation one. Put R0=2^c/5^z=F f. Since 3/4<=R0<8/3, we have z>=0 (z<0 would give R0>=10) and 5^z<=(4/3)2^c<=5^c, so z<=c. Also 5^z<2^(c+1). If z>0 the denominator of R0 is coprime to S_d; if z=0, R0=2^c>=2. Thus (2) applies with B=5^z<=2^(c+1). Using c<=2^c and 4cB<=2^(2c+3), it gives |F-R0|>=2^(-E0), where E0=(2c+3)2^c-c-1. But

    |F-R0|=F|1-f|<4*5^(-m)<=2^(2-2m).

Hence 2m<E0+2, or

    m <= M(c)=floor(((2c+3)2^c-c)/2). (3)

This is the preceding multiblock bound rederived to make the new argument independent of its external analytic estimates.

## 4. New theorem: every large radical prime has a controlled gap

Split d=d0*Q where Q>1 is squarefree and gcd(Q,d0)=1. Equivalently remove a nonempty subset of primes having exponent exactly one. Then b*d0/rad(d0)=m. Put H=b*phi(d0)=m*phi(rad(d0)), f0=A_(d0)/5^H, r=min prime divisor of Q and eps=(-1)^omega(Q). In (1) those divisors v of rad(d) with v|rad(d0) have Möbius sign eps*mu(rad(d0)/v). The remaining divisors all satisfy v>=r. Hence

    f=f0^eps E1,  s1<=x^r/(1-x),
    |E1-1|<=s1/(1-s1)<2*5^(-mr). (4)

Here s1<=1/4 and (1-x)^-1<=5/4, so s1/(1-s1)<= (5/3)*5^(-mr). Define the rational target t=R0/f0^eps. The actual F satisfies t=F E1. Consequently

    |F-t|<4*5^(-mr). (5)

Crucial nonzero gap: t has a denominator >1 whose prime divisors are absent from S_d. If eps=-1, t=2^c A_(d0)/5^(H+z), so its reduced denominator is exactly 5^(H+z)>1. If eps=+1, t=2^c 5^(H-z)/A_(d0). Every ordinary prime dividing A_(d0) survives in its denominator, since the numerator consists of powers of 2 and 5 (if H-z<0 the additional denominator is a power of 5). Such a prime exists by Section 3; it cannot belong to S_d because A_(d0) is a distinct source factor, and ordinary supply is unique. All denominator primes are either among those ordinary primes, or 2 or 5, and thus absent from S_d. In both cases the reduced denominator B satisfies

    1<B<=5^(H+c+1),

using z<=c and A_(d0)<5^(H+1). This protection of the denominator by the *other packet* is why a single primitive packet can be studied without bounding charges of the other packets. No independence of source factors at special primes is required.

Apply (2) with k<=c and 4c<=5^c (induction). Then

    |F-t| >= (1/2)5^(-E),
    E=(H+2c+1)2^c-c. (6)

Indeed B<=5^(H+c+1), 4cB<=5^(H+2c+1); add the denominator exponents H+c+1+(H+2c+1)(2^c-1)=E. If mr>=E+2, (5) gives |F-t|<(4/25)5^(-E), contradicting (6). Thus the new bound, valid for EVERY such split, is

    m*r <= (H+2c+1)2^c-c+1,
    r <= 2^c*(phi(rad(d0))+2c+1). (7)

The second follows from H=m*phi(rad(d0)), m>=1, c>=1. There is no assumption on omega(d), the number of other source factors, their charges, or global X. A large prime separated from the product of the preceding radical primes forces a large *local* c. For example when d is squarefree and d0=1, its least prime factor r satisfies r<=2^c(2c+2). More generally put all repeated primes in d0 and add remaining primes in ascending order; (7) bounds every next prime independently of how many primes remain.

## 5. Explicit absolute bound on the packet index in terms of c and K

Suppose omega(d)<=K; this is the additional hypothesis of this corollary, not of (7). Define M=M(c) from (3) and

    R_0=M,
    R_(j+1)=2^c R_j(R_j+2c+1), j>=0. (8)

Start the core with all prime powers p^j||d having j>=2. Its radical is a divisor of m and hence <=M; this also holds for empty core. Add the remaining squarefree primes in ascending order. At each step, by (7), next r<=2^c*(phi(rad(core))+2c+1)<=2^c*(rad(core)+2c+1). Thus after j steps the core radical is <=R_j by monotonicity, and there are at most K steps. Finally

    b*d=m*rad(d) <= M(c)*R_K. (9)

For the top primitive factor d=u=e/b this is an explicit e bound using ONLY its charge c and K=omega(u). In particular a sequence e->infinity with bounded K necessarily has c_top->infinity, even if other charges and global X are arbitrarily large. For general K this bound is not uniform: the recursion length can grow. We did not prove K bounded by the top charge. Although earlier multiblock results imply e bounded from a cap on the maximum of ALL five charges, they do not imply (9) from a cap on the charge of just the top factor. This is the distinction. When K=1, earlier odd-quotient bounds may be numerically stronger; no numerical superiority is claimed.

## 6. Binary analogue: rational limit of a single primitive packet

Take beta=2, alpha=5 and a sequence of exact solutions and their primitive packets d_j, with b_j*d_j->infinity, 1<=c_j<=C0, and omega(d_j)<=K0. No bound on total X is required. The conclusion below is a necessary condition for such a sequence, not a contradiction in every case.

For x=2^-m<=1/2, separate v=1 in (1); the sum over other (odd) v>=3 is <=x^3/(1-x^2)<=1/6. Thus f is between (1/(1+x))*(5/6)>=5/9 and (1+x)*(6/5)<=9/5. Consequently R0=5^c/2^z=F f lies in [5/9,18/5), so 1<=z<=3c+1. Pass to fixed c,z and a subsequence with m_j->infinity or m_j=m fixed.

* If m_j->infinity, f_j->1 uniformly by the geometric-product estimate, and F_j->5^c/2^z with nontrivial dyadic denominator.
* If m is fixed, b and every repeated prime and its multiplicity can be fixed on a subsequence (all divide m or are bounded by m). The bounded number of distinct primes allows a further subsequence in which the stable primes give a fixed core d0, and the remaining squarefree primes all tend to infinity. At least one prime escapes, since b*d_j diverges. Fix the parity of the number of escaping primes, eps=(-1)^omega(d_j/d0). The same omission argument (4), now with x=2^-m, proves f_j->f0^eps, where f0=A_(d0)/2^H. Thus F_j tends to t=(5^c/2^z)/f0^eps. If eps=-1, t has nontrivial dyadic denominator. If eps=+1 and A_(d0) has an ordinary prime divisor, that divisor survives in the reduced denominator and is absent from S_dj for every j.

It remains to handle when A_(d0) has no ordinary prime factor. It is odd and >1 by the bound f>=5/9, hence a power of 5. Under (E) the whole binary source has v5(2^a+1)<=2: 125|2^a+1 forces a=50 mod100 by ord_125(2)=100; 41 and 101 both divide 2^50+1 and hence the source; both successors are divisible by 3, impossible by unique supply. The numerical order and divisibility checks are elementary. Thus A_(d0)<=25, and 2^H<=45, so H<=5. Since phi(d0)^2>=d0 for odd d0 (check prime powers p>=3 and multiply), d0<=25, and the only odd d0 with phi(d0)<=5 are 1,3,5. Enumerating b powers of 2 with b*phi(d0)<=5 gives A_(d0) in {3,5,17,13,11}. The only power of 5 is A_(d0)=5 at b=2,d0=1,H=2. In that case eps=+1 gives t=5^(c-1) 2^(2-z). A feasible limit has 1<=t<=2. If z>2, the denominator is dyadic and nontrivial. Otherwise t>=5 when c>=2; for c=1 the only feasible possibilities are t=1 or t=2. In particular t=1 is possible in this reasoning exactly at c=1,z=2,b=2,d0=1, eps=+1 and m=2. This is a genuine unresolved exception: the normalized limiting target is 1, and the packet can escape to infinity in every ordinary label without contradicting abundance. We do NOT claim actual solutions with this behavior exist. In fact the scalar degeneracy cannot be removed by a uniform positive gap based solely on this normalized factor. For b=2,d=r*s with distinct odd primes r,s, x=1/4, one has exactly f=(1+x)(1+x^(rs))/[(1+x^r)(1+x^s)] < 5/4. The scalar 5/(4f) is >1 and tends to 1 as both primes tend to infinity. This is a statement about cyclotomic normalization only, not an admissible exact-balance forest or counterexample to H2.

The limit t is therefore rational, with either (i) nontrivial denominator containing a prime absent from all S_dj, (ii) t=2, or (iii) the specified exceptional case t=1. For the passage to a limit of prime sets, use the preceding uniform tail lemma, reproduced here: select one child per nonleaf, partitioning any finite complete forest into upward paths. A path starting at p has F<=U(p)=(p+1)/(p-1), since for the next q>=2p-1, (1+1/p)U(q)<=U(p). Every true leaf is 2^h5^t-1, h>=1,t>=0. For N>=32 let H_N=floor(log2(N+1)), T_N=floor(log5(N+1)); the sum of 2/(p+1) over all smooth-minus-one labels >N is at most Z(N)=5(H_N+2)/(2(N+1)) by summing the geometric series over t for h<=H_N and over h>H_N separately. High-leaf paths contribute <=1/(1-Z(N)); there are at most H_N(T_N+1) paths beginning at low leaves, and each suffix above N contributes <=U(N). Thus uniformly

    1<=F({p>N})<=U(N)^[H_N(T_N+1)]/(1-Z(N)) ->1.

This works regardless of charge, number of leaves, or forest size. Take a diagonal subsequence of membership in S_dj; closure and unique ordinary supply persist, and the abundance of the limiting set equals t by the uniform tail. In case (i) a finite set cannot have this abundance, since its denominator uses only its own labels. In case (ii) no finite forest can have abundance 2: a nonempty finite set of ordinary primes has its largest prime in the reduced denominator (no smaller odd prime's successor is large enough to contain it), and the empty product is 1. Case (iii) has necessarily empty limit, since every nonempty prime set has abundance>1.

Outside (iii), the limit is infinite and cannot consist of one infinite unary prime ray and finitely many other vertices. The previous irrational ray theorem (local archive `e1052_rational_ray_20261204/PROOF.md`, rechecked) states that an infinite ray p_i=m_i p_(i-1)-1, with m_i>=2 supported on {2,5}, has irrational abundance. Brief proof: M_i=prod m_j, p_i/M_i->z0>0, ray product=(p_0+1)/z0. If z0=A/d is rational, discard the finite initial segment containing all last occurrences of primes occurring only finitely often in m_i. Remove the full active-alphabet smooth part of d, leaving d0. For large i the states r_i=d0(p_i-M_i z0) are integers in [1,d0] coprime to all active primes (the tail sum gives 0<delta_i<=1, and M_i*A/d after multiplication by d0 is divisible by each active prime). Recurrence r_(i+1)+d0=m_(i+1)r_i gives a unique predecessor and multiplier by extracting the entire active smooth part. An infinite walk in the finite graph with indegree<=1 must eventually follow a cycle, so the multipliers are eventually periodic. One period gives x->Cx-D with C supported on {2,5}. Modulo a prime of the periodic ray this is a permutation, so a later strictly larger prime is divisible by that prime, contradiction. Multiplying an irrational ray abundance by the positive rational product of finitely many other labels preserves irrationality.

If the limiting forest has finitely many leaves, there are finitely many branching vertices: any finite downward-closed prefix has sum of (child count-1) over nonleaves equal to leaves minus roots, bounded by total leaf count. The selected paths therefore split the forest into finitely many chains, eventually unary if infinite. An infinite forest with finite leaves and at most one infinite path would be a single infinite unary ray plus finitely many vertices, impossible by the preceding theorem. Hence outside (iii), the limit either has infinitely many leaves or has at least TWO disjoint infinite upward rays. In particular it has at least two distinct persistent true leaves. (A single leaf forces a single path.) The finite-cardinality binary packet subclass is excluded outside (iii). This applies to primitive packets, not merely odd quotients; multiple escaping primes and a nontrivial fixed core are explicitly included. Zero charge is not covered by this binary theorem.

## 7. Scope, experiments, and next obligations

Bounded X: earlier results bound e and omega(odd part a) in terms of X. Thus for positive-charge escaping binary packets the new theorem covers all possible bounded-radical patterns, but multiple rays, infinite leaves and the degenerate unit-charge case remain. It does not prove that a is bounded. Unbounded X: the new five theorem shows that for bounded omega(odd part e), even a cap on just the top charge is impossible along e->infinity; it gives an explicit successor-prime gap for arbitrary omega, but does not exclude densely growing radicals or a growing top charge. No assumption on radical cardinality has been proved for all H2. No completion percentage or solution is claimed.

Numerical work: `verify.py` independently constructs integer cyclotomic factors by recursive exact division, checks the geometric omission identity, denominator bounds, rational gap cases, and recurrence thresholds. `audit.py` evaluates cyclotomic factors via a separate Möbius formula and checks counts and exact rational identities. Source-only forest controls use factorization and a deterministic 64-bit Miller–Rabin check of factor labels; complete balance controls are the known small-support examples listed in JSON. No full five source with nontrivial odd part survived the tiny e<=27 source-only test; three individually admissible packet/core pairs were checked separately. These are regression examples, not H2 solutions or all-exponent searches. We do not infer an exclusion for larger e from this experiment. Prior archive hashes checked; earlier proofs are not considered formally verified by a SHA match.

The new main theorem is elementary, with no Matveev, CZ, or unproved analytic conjecture. Its arithmetic glue has a Lean candidate; the full forest and cyclotomic model are not formalized in this file. Exact official parent/checker unavailable locally; no original-H2 submission file created. Toolchain pins: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. See environment.log and UCRT64.md. No GitHub communication, lease or PR operations, following the specific suspension instruction. The next priority is to remove the bounded-radical condition on the five single-packet theorem or to control the large top charge; for bounded X, to connect the persistent binary leaves/rays with the source-order constraints. Repeatedly enlarging finite exponent sweeps does not address either obligation.
